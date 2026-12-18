-- Prove2me | Theorems.hex_5d.hex_a0.Thm_NestedCollisionTS_lemma_8_6
-- name    : NestedCollisionTS.lemma_8_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:18.595044+00:00
-- url     : https://prove2.me/theorems/5da0a991-a680-5c89-90af-fe640e42cf61
-- title:
--   Lemma 8.6 — Expt_Standard and Expt_Compressed give every set of results the same probability
-- statement:
--   **Lemma 8.6** (arXiv:2602.23763v3, p. 44). For every algorithm $\mathcal A'$, every $K$ and every set $R$ of results, $\Pr[R\subseteq\mathrm{Expt}^{\mathcal A'}_{\mathsf{Standard}}(\Pi_{\mathsf{predicate}},K)]=\Pr[R\subseteq\mathrm{Expt}^{\mathcal A'}_{\mathsf{Compressed}}(\Pi_{\mathsf{predicate}},K)]$ (Figures 7 and 8). The paper takes $R\subseteq\{\mathsf{PredicatePassed},\mathsf{PredicateFailed},\mathsf{Accept0},\mathsf{Accept1},\mathsf{Rejected\_0},\mathsf{Rejected\_1}\}$.
--
--   Differences from the source:
--   - generalization: a projector Π_predicate and R ⊆ {PredicatePassed, PredicateFailed, Accept0, Accept1, Rejected_0, Rejected_1} → any operator Π_predicate and any list of results; reason: the paper applies the lemma to Π^{(k)}_alter, which is not a projector; the proof (the database differs by DecompressAll) uses no property of Π_predicate; results the experiments never record have probability 0 on both sides
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: 2-outcome measurements (Π, I − Π) with Π = Π^{(k)}_alter, which is not a projector (Figures 6-9) → the experiments are sequences of branches ρ ↦ Π ρ Π†, ρ ↦ (I−Π) ρ (I−Π)†; Pr[R ⊆ Expt] is the total trace of the branches recording every result of R; reason: this is how the proofs (pp. 42-43) compute the probabilities
--   - reading: "count how many distinct ℓ-tuples outputted by the prover have sum y" (Figures 7-9) → the number of valid tuples t with r(t) ≠ 0 and H-sum y (H read from the decompressed D); reason: p. 41: 𝒜' outputs t if r(t) is non-zero; distinct tuples read as valid tuples
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.6, p. 44

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.6** (arXiv:2602.23763v3, p. 44). For any algorithm `𝒜'` the probability that any event
occurs in the experiment `Expt_Standard` is the same as in `Expt_Compressed`: for any `K` and any
subset `R ⊆ {PredicatePassed, PredicateFailed, Accept0, Accept1, Rejected_0, Rejected_1}`,
`Pr[R ⊆ Expt^{𝒜'}_{Standard}(Π_predicate, K)] = Pr[R ⊆ Expt^{𝒜'}_{Compressed}(Π_predicate, K)]`
(Figures 7 and 8). Stated for every operator `Π_predicate` (the paper's predicate is
`Π^{(k)}_{alter}`, which is not a projector) and every list of results. -/
theorem lemma_8_6 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (Ppred : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (K : ℕ) (R : List Outcome) :
    exptStandard A' Ppred K R = exptCompressed A' Ppred K R := by sorry

end NestedCollisionTS
