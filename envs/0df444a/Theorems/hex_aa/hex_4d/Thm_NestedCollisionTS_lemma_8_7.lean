-- Prove2me | Theorems.hex_aa.hex_4d.Thm_NestedCollisionTS_lemma_8_7
-- name    : NestedCollisionTS.lemma_8_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:44.721327+00:00
-- url     : https://prove2.me/theorems/aa4dd3bb-7787-58f6-8930-8e4538b2aac9
-- title:
--   Lemma 8.7 — conditional success in Expt_Standard ≤ good-structure acceptance plus bad-structure probability (corrected: structure projector Π_{≤k₀}∏Π^{i,*}_{≤k_i})
-- statement:
--   **Lemma 8.7** (arXiv:2602.23763v3, pp. 45-46). For every $k_1,\dots,k_\ell<K$ (and every $k_0$), with predicate $\Pi^{(k)}_{\mathsf{alter}}$:
--   $$\frac{\Pr[\{\mathsf{PP},\mathsf{A0}\}\subseteq\mathrm{Std}]}{\Pr[\mathsf{PP}\in\mathrm{Std}]}+\frac{\Pr[\{\mathsf{PP},\mathsf{A1}\}\subseteq\mathrm{Std}]}{\Pr[\mathsf{PP}\in\mathrm{Std}]}\le2\frac{\Pr[\{\mathsf{PP},\mathsf{Good},\mathsf{A0}\}\subseteq\mathrm{Str}]}{\Pr[\{\mathsf{PP},\mathsf{Good}\}\subseteq\mathrm{Str}]}+2\frac{\Pr[\{\mathsf{PP},\mathsf{Good},\mathsf{A1}\}\subseteq\mathrm{Str}]}{\Pr[\{\mathsf{PP},\mathsf{Good}\}\subseteq\mathrm{Str}]}+4\frac{\Pr[\{\mathsf{PP},\mathsf{Bad}\}\subseteq\mathrm{Str}]}{\Pr[\mathsf{PP}\in\mathrm{Str}]}.$$
--   Here $\mathrm{Std}=\mathrm{Expt}_{\mathsf{Standard}}(\Pi^{(k)}_{\mathsf{alter}},K)$ and $\mathrm{Str}=\mathrm{Expt}_{\mathsf{Structured}}(\Pi^{(k)}_{\mathsf{alter}},K,k_0,\dots,k_\ell)$.
--
--   Differences from the source:
--   - correction: Π_structure = Π_{>k₀} ∏_{i=1}^ℓ Π^{i,*}_{>k_i} (Figure 9) → Π_structure = Π_{≤k₀} ∏_{i=1}^ℓ Π^{i,*}_{≤k_i}; reason: the text after Figure 9 (p. 45) defines GoodStructure as "no i ∈ {0,…,ℓ}, y with more than k_i i-tuples of sum y"; the printed product of the ">" projectors would make a good structure mean that every count is exceeded
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: 2-outcome measurements (Π, I − Π) with Π = Π^{(k)}_alter, which is not a projector (Figures 6-9) → the experiments are sequences of branches ρ ↦ Π ρ Π†, ρ ↦ (I−Π) ρ (I−Π)†; Pr[R ⊆ Expt] is the total trace of the branches recording every result of R; reason: this is how the proofs (pp. 42-43) compute the probabilities
--   - reading: "count how many distinct ℓ-tuples outputted by the prover have sum y" (Figures 7-9) → the number of valid tuples t with r(t) ≠ 0 and H-sum y (H read from the decompressed D); reason: p. 41: 𝒜' outputs t if r(t) is non-zero; distinct tuples read as valid tuples
--   - encoding: ratios of probabilities → real division, with x/0 = 0; reason: a zero denominator forces a zero numerator (the numerator event is contained in the denominator event)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.7, p. 45

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.7** (arXiv:2602.23763v3, pp. 45-46). For any `k₁, …, k_ℓ < K` (and any `k₀`), the
conditional success in the standard experiment given that the predicate test passed is bounded by
the conditional acceptance given a good structure plus the conditional probability of a bad
structure (Figures 7 and 9, predicate `Π^{(k)}_{alter}`, `kk i = k_i`):
`Pr[{PP, A0} ⊆ Std]/Pr[PP ∈ Std] + Pr[{PP, A1} ⊆ Std]/Pr[PP ∈ Std]
 ≤ 2 Pr[{PP, Good, A0} ⊆ Str]/Pr[{PP, Good} ⊆ Str] + 2 Pr[{PP, Good, A1} ⊆ Str]/Pr[{PP, Good} ⊆ Str]
   + 4 Pr[{PP, Bad} ⊆ Str]/Pr[PP ∈ Str]`.
The structure projector is the corrected one of Figure 9 (`Π_{≤k₀} ∏ Π^{i,*}_{≤k_i}`, see
`piStructure`). Quotients with zero denominator are `0`. -/
theorem lemma_8_7 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (k K : ℕ) (kk : ℕ → ℕ) (hkk : ∀ i ∈ Finset.Icc 1 l, kk i < K) :
    exptStandard A' (piAlter A' yH k) K [.predicatePassed, .accept0] /
          exptStandard A' (piAlter A' yH k) K [.predicatePassed] +
        exptStandard A' (piAlter A' yH k) K [.predicatePassed, .accept1] /
          exptStandard A' (piAlter A' yH k) K [.predicatePassed] ≤
      2 * (exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept0] /
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure]) +
        2 * (exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept1] /
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure]) +
        4 * (exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .badStructure] /
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed]) := by sorry

end NestedCollisionTS
