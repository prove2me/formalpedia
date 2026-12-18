-- Prove2me | Theorems.hex_b1.hex_4d.Thm_NestedCollisionTS_lemma_8_5
-- name    : NestedCollisionTS.lemma_8_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:09.979151+00:00
-- url     : https://prove2.me/theorems/b14df7c7-b2f3-5fc5-9852-5ab9a39c50b4
-- title:
--   Lemma 8.5 — Expt_FlipTest(k) versus Expt_Standard(Π^{(k−1)}_alter, K): equal predicate probability; acceptance ≤ 8K/M^ℓ·Pr[PP] + 4Pr[PP,A0] + 4Pr[PP,A1]
-- statement:
--   **Lemma 8.5** (arXiv:2602.23763v3, pp. 41-42). For every $k\ge1$ and $K$:
--   - $\Pr[\mathsf{PredicatePassed}\in\mathrm{Expt}_{\mathsf{FlipTest}}(k)]=\Pr[\mathsf{PredicatePassed}\in\mathrm{Expt}_{\mathsf{Standard}}(\Pi^{(k-1)}_{\mathsf{alter}},K)]$;
--   - $\Pr[\{\mathsf{PredicatePassed},\mathsf{Accepted}\}\subseteq\mathrm{Expt}_{\mathsf{FlipTest}}(k)]$ is at most $\frac{8K}{M^\ell}\Pr[\mathsf{PP}\in\mathrm{Std}]+4\Pr[\{\mathsf{PP},\mathsf{Accept0}\}\subseteq\mathrm{Std}]+4\Pr[\{\mathsf{PP},\mathsf{Accept1}\}\subseteq\mathrm{Std}]$.
--
--   Here $\mathrm{Std}=\mathrm{Expt}_{\mathsf{Standard}}(\Pi^{(k-1)}_{\mathsf{alter}},K)$; the experiments are those of Figures 6 and 7.
--
--   Differences from the source:
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: 2-outcome measurements (Π, I − Π) with Π = Π^{(k)}_alter, which is not a projector (Figures 6-9) → the experiments are sequences of branches ρ ↦ Π ρ Π†, ρ ↦ (I−Π) ρ (I−Π)†; Pr[R ⊆ Expt] is the total trace of the branches recording every result of R; reason: this is how the proofs (pp. 42-43) compute the probabilities
--   - reading: "count how many distinct ℓ-tuples outputted by the prover have sum y" (Figures 7-9) → the number of valid tuples t with r(t) ≠ 0 and H-sum y (H read from the decompressed D); reason: p. 41: 𝒜' outputs t if r(t) is non-zero; distinct tuples read as valid tuples
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.5, p. 41

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.5** (arXiv:2602.23763v3, pp. 41-42). For any `k ≥ 1` and `K`,
`Pr[PredicatePassed ∈ Expt^{𝒜',{y_H}}_{FlipTest}(k)] = Pr[PredicatePassed ∈ Expt^{𝒜'}_{Standard}(Π^{(k-1)}_{alter}, K)]`
and
`Pr[{PredicatePassed, Accepted} ⊆ Expt_{FlipTest}(k)] ≤ (8K/M^ℓ) Pr[PredicatePassed ∈ Expt_{Standard}(Π^{(k-1)}_{alter}, K)]
 + 4 Pr[{PredicatePassed, Accept0} ⊆ Expt_{Standard}(Π^{(k-1)}_{alter}, K)] + 4 Pr[{PredicatePassed, Accept1} ⊆ Expt_{Standard}(Π^{(k-1)}_{alter}, K)]`
(Figures 6 and 7). -/
theorem lemma_8_5 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (k K : ℕ) (hk : 1 ≤ k) :
    exptFlipTest A' yH k [.predicatePassed] =
        exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed] ∧
      exptFlipTest A' yH k [.predicatePassed, .accepted] ≤
        8 * (K : ℝ) / (M : ℝ) ^ l *
            exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed] +
          4 * exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed, .accept0] +
          4 * exptStandard A' (piAlter A' yH (k - 1)) K [.predicatePassed, .accept1] := by sorry

end NestedCollisionTS
