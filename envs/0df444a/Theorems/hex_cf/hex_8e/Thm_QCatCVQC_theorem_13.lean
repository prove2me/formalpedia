-- Prove2me | Theorems.hex_cf.hex_8e.Thm_QCatCVQC_theorem_13
-- name    : QCatCVQC.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:34.617337+00:00
-- url     : https://prove2.me/theorems/cf8e29ab-221d-50f0-b3fe-167e50dfe1bd
-- title:
--   Theorem 13 — one-copy X/Z Hamiltonian (adapted from [MN25])
-- statement:
--   Let $\mathcal L\in\mathsf{QMA}_{1-\mathrm{negl},\mathrm{negl}}$ with verifier $V_{\mathsf{QMA}}$. There is an efficient reversible honest encoding, using one copy of the witness, into a Hamiltonian $H_x=\sum_{j=1}^M\Pi_j$ with polynomially many six-local projector terms, each diagonal in the $X$ or $Z$ basis. For final circuit length $T$, an input accepted with probability $p_{\mathrm{acc}}$ has ideal history energy
--
--   $$\langle H_x\rangle\le\frac{1-p_{\mathrm{acc}}+2\xi}{T+1}.$$
--
--   The uniform-term test rejects $\rho$ with probability $\mathrm{Tr}(H_x\rho)/M$; an implementation of the honest history preparation within trace distance $\zeta$ adds at most $\zeta$. With $\xi,\zeta=2^{-(\lambda+n)}$ the honest test has completeness $1-\mathrm{negl}(\lambda)$, and on NO instances every state has energy at least $1/\mathrm{poly}(\lambda,n)$ and rejection probability at least $g=1/\mathrm{poly}(\lambda,n)$.
--
--   Differences from the source:
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with λ < |x| ≤ q(λ); reason: 'All of the above holds for λ < n = |x| ≤ q(λ)' (p. 44)
--   - reading: QMA_{1−negl(λ), negl(λ)} → 1 − a(n) and b(n) negligible in n; reason: thresholds are functions of n (Definition 4); n and λ are polynomially related on the allowed instances
--   - encoding: the ideal history state of the final circuit of length T → W|ψ⟩ = (T+1)^{-1/2} Σ_{t=0}^{T} (G_t ⋯ G_1 |ψ⟩|φ₀⟩) ⊗ |clock_t⟩ for unitaries G_1, …, G_T, a fixed ancilla state |φ₀⟩ and orthonormal clock states, up to a relabelling of the computational basis; reason: the final circuit of [MN25] is not formalized; the history-state form ties T to the encoding as on p. 45 ('appending a clock in (T+1)^{-1/2} Σ_t |t⟩ and applying the first t implemented gates controlled on the clock')
--   - encoding: the ideal history state and its implementation → an isometry W (ideal) and a uniformly generated gate sequence on the witness and |0⟩ ancillas (implemented); reason: reversible encoding using one witness copy
--   - reading: 'Testable soundness of the resulting CVQC follows from Theorem 12' → not restated; reason: a pointer to Theorem 12, not a separate claim
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 45 (PDF 48), Theorem 13; p. 46, construction details

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 13 (Adapted from [MN25])** (arXiv:2602.09282v2, p. 45, PDF 48). Let
`L ∈ QMA_{1−negl, negl}` with verifier `V_QMA`. There is an efficient reversible honest encoding, using
one copy of its witness, into a Hamiltonian `H_x = Σ_{j=1}^M Π_j` with polynomially many six-local
projector terms, each diagonal in the `X` or `Z` basis. For final circuit length `T`, an input accepted
with probability `p_acc` has ideal history energy `⟨H_x⟩ ≤ (1 − p_acc + 2ξ)/(T + 1)`. The uniform-term
test rejects `ρ` with probability `Tr(H_x ρ)/M`. An implementation of the honest history preparation
within trace distance `ζ` adds at most `ζ` to this rejection probability. With `ξ, ζ = 2^{−(λ+n)}`, the
honest test has completeness `1 − negl(λ)`, while on NO instances every state has energy at least
`1/poly(λ, n)` and test rejection probability at least `g = 1/poly(λ, n)`.

`QMA_{1−negl,negl}`: `1 − a` and `b` negligible in `n`. The ideal history encoding is an isometry `W`,
the history state of a final circuit `G_1, …, G_T` (`T + 1` orthonormal clock branches, the witness
with a fixed ancilla state at time `0`); the implemented encoding is a uniformly generated circuit on
the witness (wires `0 …`) and `|0⟩` ancillas; instances `λ < n ≤ q(λ)`. -/
theorem theorem_13 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (Vq : QMAVerifier G) (a b : ℕ → ℝ) (hdec : Vq.Decides L a b)
    (ha : Negligible fun n => 1 - a n) (hb : Negligible b) (q : Polynomial ℕ) :
    ∃ (H : ZXHam) (T : ℕ → Str → ℕ)
      (Wi : (l : ℕ) → (x : Str) → Matrix (Bits (H.N l x)) (Bits (Vq.wlen x.length)) ℂ)
      (Enc : (l : ℕ) → (x : Str) → GateSeq G (H.N l x)),
      H.IsEfficient 6 ∧
      IsUniform (fun s : Σ m, GateSeq G m => encSeq s.2)
        (fun s => ⟨H.N (unaryVal (comp s 0)) (comp s 1), Enc (unaryVal (comp s 0)) (comp s 1)⟩) ∧
      (∀ l x, Vq.wlen x.length ≤ H.N l x ∧ (Wi l x)ᴴ * Wi l x = 1) ∧
      -- the ideal encoding is the history state of a final circuit `G_1, …, G_T` of length `T`:
      -- `W|ψ⟩ = (T+1)^{-1/2} Σ_{t=0}^{T} (G_t ⋯ G_1 |ψ⟩|φ₀⟩) ⊗ |clock_t⟩`, with a fixed ancilla state
      -- `|φ₀⟩` and orthonormal clock states, up to a relabelling of the computational basis
      (∀ l x, ∃ (d c : ℕ) (e : Bits (H.N l x) ≃ Bits (Vq.wlen x.length + d) × Bits c)
          (φ₀ : Bits d → ℂ) (clk : Fin (T l x + 1) → Bits c → ℂ)
          (Gs : Fin (T l x) → Matrix (Bits (Vq.wlen x.length + d)) (Bits (Vq.wlen x.length + d)) ℂ),
        IsUnitVec φ₀ ∧
        (∀ t t', star (clk t) ⬝ᵥ clk t' = if t = t' then 1 else 0) ∧
        (∀ t, Gs t ∈ Matrix.unitaryGroup (Bits (Vq.wlen x.length + d)) ℂ) ∧
        ∀ (ψ : Bits (Vq.wlen x.length) → ℂ) (y : Bits (H.N l x)),
          (Wi l x *ᵥ ψ) y = (1 / Real.sqrt ((T l x : ℝ) + 1) : ℂ) * ∑ t : Fin (T l x + 1),
            clk t (e y).2 *
              (((List.finRange (T l x)).foldl
                  (fun U s => if s.val < t.val then Gs s * U else U) 1) *ᵥ
                (fun z => ψ (splitBits _ _ z).1 * φ₀ (splitBits _ _ z).2)) (e y).1) ∧
      (∀ l x, l < x.length → x.length ≤ q.eval l →
        let ξ : ℝ := 1 / 2 ^ (l + x.length)
        let ζ : ℝ := 1 / 2 ^ (l + x.length)
        let σ := fun ψ : Bits (Vq.wlen x.length) → ℂ =>
          seqU (Enc l x) * proj (placeEmbed (H.N l x) 0 (Vq.wlen x.length) *ᵥ ψ) * (seqU (Enc l x))ᴴ
        (∀ ψ, IsUnitVec ψ →
          expect (H.H l x) (Wi l x *ᵥ ψ) ≤ (1 - expect (Vq.M x) ψ + 2 * ξ) / (T l x + 1)) ∧
        (∀ ρ, H.rej l x ρ = accProb (H.H l x) ρ / (H.terms l x).length) ∧
        (∀ ψ, IsUnitVec ψ → traceDist (σ ψ) (proj (Wi l x *ᵥ ψ)) ≤ ζ ∧
          H.rej l x (σ ψ) ≤ H.rej l x (proj (Wi l x *ᵥ ψ)) + ζ)) ∧
      (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ l x, x ∈ L.yes → l < x.length → x.length ≤ q.eval l →
        ∀ ψ, IsUnitVec ψ → a x.length ≤ expect (Vq.M x) ψ →
          H.rej l x (seqU (Enc l x) * proj (placeEmbed (H.N l x) 0 (Vq.wlen x.length) *ᵥ ψ) *
            (seqU (Enc l x))ᴴ) ≤ μ l) ∧
      (∃ p : Polynomial ℕ, ∀ l x, x ∈ L.no → l < x.length → x.length ≤ q.eval l → ∀ ρ, IsDensity ρ →
        1 / (((p.eval (l + x.length) : ℕ) : ℝ) + 1) ≤ accProb (H.H l x) ρ ∧
        1 / (((p.eval (l + x.length) : ℕ) : ℝ) + 1) ≤ H.rej l x ρ) := by sorry

end QCatCVQC
