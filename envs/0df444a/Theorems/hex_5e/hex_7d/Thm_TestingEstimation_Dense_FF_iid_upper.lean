-- Prove2me | Theorems.hex_5e.hex_7d.Thm_TestingEstimation_Dense_FF_iid_upper
-- name    : TestingEstimation.Dense.FF.iid_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:30.142501+00:00
-- url     : https://prove2.me/theorems/5e7d0c07-3f26-4cce-a706-9669e3077f76
-- title:
--   Subsampling upper bound for i.i.d. samples of a dense CSP
-- statement:
--   Let $X,A$ be finite nonempty, $Q=|A|$, $k\ge1$, $2\le T\le N$, $\sigma\ge1$, $\varepsilon,t>0$. Let $P:X^k\times A^k\to[0,1]$ vanish on tuples with a repeated vertex and let $O\ge\mathbb E_{v\in X^k}P(v;\varphi\circ v)$ for every labeling $\varphi:X\to A$. For every rule $\psi$ assigning a labeling $\psi(u)\in A^N$ of the sample positions to each sample $u\in X^N$,
--
--   $$\mathbb E_u\,\mathbb E_{i\in[N]^k}P\big(u\circ i;\psi(u)\circ i\big)\le O+\frac{k^2}{T}+2k\Big(\varepsilon+\frac{k^2}{\sigma}\Big)+2NQe^{-2\varepsilon^2\sigma/k^2}+\frac{2k^2}{N}+t+Q^{T\sigma}e^{-2t^2N/k^2}+\frac{kT\sigma}{N},$$
--
--   with $u$ uniform on $X^N$. In particular the expected optimum of the sampled instance exceeds the optimum by an error polynomially small in the parameters.
--
--   This is the hard direction of the subsampling theorem, in the i.i.d. model: restrict to balanced tuples (losing $k^2/T$), replace the sample optimum by the seeded best-response extension, and bound all extensions simultaneously by a union bound.
--
--   **Formalization Note** The maximum over sample labelings is expressed through an arbitrary rule `ψ`.
-- source:
--   BCCFM arXiv:2608.00203, Theorem 3.3 (p. 7), i.i.d.-positions form; used for Theorem 3 of Carenini et al. (STOC 2027 #583, p. 16)

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem iid_upper {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    (k N T σ : ℕ) (hk : 1 ≤ k) (hT : 2 ≤ T) (hTN : T ≤ N) (hσ : 1 ≤ σ)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (hP0 : ∀ v ζ, ¬ Function.Injective v → P v ζ = 0)
    (O : ℝ) (hO : ∀ φ : X → A, mean (fun v : Fin k → X => P v (φ ∘ v)) ≤ O)
    (ψ : (Fin N → X) → Fin N → A) (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N => P (u ∘ i) (ψ u ∘ i))) ≤
      O + (k:ℝ) ^ 2 / T + 2 * k * (ε + (k:ℝ) ^ 2 / σ) +
        2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) +
        2 * (k:ℝ) ^ 2 / N + t +
        (Fintype.card A : ℝ) ^ (T * σ) * Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) +
        k * T * σ / N := by sorry

end TestingEstimation.Dense.FF
