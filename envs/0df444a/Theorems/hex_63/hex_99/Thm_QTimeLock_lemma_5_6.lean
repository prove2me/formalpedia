-- Prove2me | Theorems.hex_63.hex_99.Thm_QTimeLock_lemma_5_6
-- name    : QTimeLock.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:58.276217+00:00
-- url     : https://prove2.me/theorems/6399e54e-6d09-5ba1-a347-ef43ece674a9
-- title:
--   Lemma 5.6 — security of Construction 3.1: $\Pr[s'=s]\le\frac12+2r\sqrt{p\beta^\lambda}=\frac12+\mathrm{negl}(\lambda)$
-- statement:
--   Let $T=T(\lambda)\ge3$ be a polynomially bounded integer delay, $p=p(\lambda)\ge1$ a polynomially bounded integer query width, and $r=r(\lambda)=o(T)$ a nonnegative integer number of rounds. Let the construction use $[\lambda k,k,\lambda]$-codes $C_{\lambda,k}$, and set $k=k(T(\lambda))$, $N=2^k$ and $\varepsilon=2^{-\lambda/2}$.
--
--   Consider any computationally unbounded adversary that receives one puzzle $|Z\rangle\leftarrow\mathrm{PGen}^H(1^\lambda,T,s)$ for a uniform bit $s$, makes $r$ rounds of $p$-parallel queries to $H_1,\dots,H_\lambda,F$, and outputs $s'$. For every $\lambda$, it satisfies
--   $$\Pr[s'=s]\ \le\ \frac12+2r\sqrt{p\,\beta_{r,p,\varepsilon,N}^{\lambda}},\qquad \beta_{r,p,\varepsilon,N}=\frac1N+2r\sqrt{\frac{1+(p-1)\varepsilon}{N}} ,$$
--   and the function $\lambda\mapsto 2r\sqrt{p\,\beta_{r,p,\varepsilon,N}^{\lambda}}$ is negligible, so $\Pr[s'=s]=\frac12+\mathrm{negl}(\lambda)$ (Equation (8)).
--
--   The probability is over the random oracles, the uniform bit $s$, the generator's samples and all measurements. This is the security of the quantum time-lock puzzle (Definition 2.3): fewer than $o(T)$ rounds of polynomially many parallel queries reveal essentially nothing about $s$, while the honest solver succeeds with $T$ rounds (Lemmas 3.2, 4.1).
--
--   Differences from the source:
--   - reading: 'Theorem 3.1', 'Theorem 5.5' → Construction 3.1, Corollary 5.5; reason: the paper prints every environment as 'Theorem'
--   - generalization: C_{λ,k}, an [n,k,d]-code with an efficient encoding algorithm (footnote 4: the repetition code) → any injective linear encoder 𝔽₂ᵏ → 𝔽₂^{λk} whose image is a [λk, k, λ]-code (IsCodeEncoder), required for λ ≥ 1; at λ = 0 the encoder is an arbitrary linear map; reason: the footnote-4 repetition encoder (repEnc) is such an encoder for every λ ≥ 1, so the statement specializes to the instantiated construction; every linear code is encoded by its generator matrix in O(nk) bit operations, so the parenthetical excludes no linear code; for λ = 0 and k ≥ 1 no [0, k, 0]-code exists, so requiring one would make the hypothesis unsatisfiable
--   - reading: a computationally unbounded adversary making r rounds of p-parallel queries (Section 2.1) → QAdv: arbitrary isometric embedding of the input into q qubits, r query layers each followed by an arbitrary unitary, and a final arbitrary POVM; at most p oracle calls per layer, each call to one named oracle; reason: arbitrary workspace, mid-circuit measurements and channels are covered by purification and deferred measurement; unused query slots are absent calls; a call never superposes oracles, as Section 2.1 requires; the oracle each call names is fixed per layer and does not depend on measurement outcomes (the O_H^{⊗p} reading of Section 2.1)
--   - encoding: H_{i,λ}: {0,1}* → {0,1}^λ and F: {0,1}* → {0,1} → H_i on {0,1}^k × {0,1}^n and F on ({0,1}^k × {0,1}^n)^λ, uniform on the finite function space; reason: the construction only evaluates these inputs; answers elsewhere are independent uniform values an adversary can sample itself
--   - reading: polynomially bounded T, p; r = o(T); '= 1/2 + negl(λ)' → T(λ), p(λ) ≤ (λ+2)^c (published PolyBounded); r(λ)/T(λ) → 0; the bound function is Negligible (published, nonnegative); reason: standard meanings; the paper's bound term is nonnegative
--   - generalization: delays T with T = ω(1) (Section 2.2 standing assumption) → T ≥ 3 polynomially bounded, T = ω(1) not assumed; reason: the proof's estimate β ≤ 1/4 + 8r√(1+δ)/(T+1) needs only r = o(T); with T = ω(1) the statement specializes to the source's
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 20, Lemma 5.6, Equation (8); p. 21, proof

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction

set_option autoImplicit false

open PPADSIS.SubexpSIS Filter Topology

namespace QTimeLock

/-- **Lemma 5.6 (Security)** (arXiv:2609.38894v1, p. 20). Let `T = T(λ) ≥ 3` be a polynomially
bounded integer delay, `p = p(λ) ≥ 1` a polynomially bounded integer query width and `r = r(λ) = o(T)`
a nonnegative integer number of rounds, and let `C_{λ,k}` be the construction's `[λk, k, λ]`-codes.
Every (computationally unbounded) adversary that receives one puzzle `|Z⟩ ← PGen^H(1^λ, T, s)` for a
uniform bit `s` and makes `r` rounds of `p`-parallel queries to `H_1, …, H_λ, F` against
Construction 3.1 satisfies, for every `λ`,
`Pr[s' = s] ≤ 1/2 + 2r√(p β_{r,p,ε,N}^λ)` with `ε = 2^{−λ/2}`, `N = 2^k`, `k = k(T)`
(Equation (8)); and the function `λ ↦ 2r√(p β_{r,p,ε,N}^λ)` is negligible. -/
theorem lemma_5_6
    (Enc : (lam k : ℕ) → (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (hEnc : ∀ lam k, 1 ≤ lam → IsCodeEncoder (Enc lam k) lam)
    (T p r : ℕ → ℕ) (hT3 : ∀ lam, 3 ≤ T lam) (hTpoly : PolyBounded T)
    (hp1 : ∀ lam, 1 ≤ p lam) (hppoly : PolyBounded p)
    (hr : Tendsto (fun lam => (r lam : ℝ) / (T lam : ℝ)) atTop (𝓝 0)) :
    (∀ (lam : ℕ)
        (A : QAdv (constrSpec lam (kOf (T lam))) (Qb (PzWire lam (lam * kOf (T lam)))) (ZMod 2)
          (r lam)),
        A.WidthLE (p lam) →
          secProb (Enc lam (kOf (T lam))) A ≤
            1 / 2 + 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) *
              beta (r lam) (p lam) ((2 : ℝ) ^ (-(lam : ℝ) / 2)) ((2 : ℝ) ^ kOf (T lam)) ^ lam)) ∧
    Negligible (fun lam => 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) *
      beta (r lam) (p lam) ((2 : ℝ) ^ (-(lam : ℝ) / 2)) ((2 : ℝ) ^ kOf (T lam)) ^ lam)) := by sorry

end QTimeLock
