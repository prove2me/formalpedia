-- Prove2me | Theorems.hex_be.hex_86.Thm_SelectionBiasReg_lemma_C_8
-- name    : SelectionBiasReg.lemma_C_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:33.177027+00:00
-- url     : https://prove2.me/theorems/be86a2d9-f898-5d44-b518-e6d1621ae6dc
-- title:
--   Lemma C.8 — the construction violates Condition 3; some selector is not identifiable
-- statement:
--   In the construction of Theorem C.4, $(F,S,D,Q)$ violates Condition 3, and selectors are not identifiable from censored data. Both clauses are stated.
--
--   Differences from the source:
--   - generalization: $D^\star$ has a density and $\mathrm{supp}(D^\star)=\mathcal X$ → $D^\star$ any probability measure on $\mathcal X$; reason: not used by the proof; specializes to the paper's construction
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma C.8, p. 60

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma C.8 (Non-identifiability of `s⋆`)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Lemma C.8, p. 60). In the construction of the proof of Theorem C.4, the
concept classes `(F, S, D, Q)` violate Condition 3. In particular, there exists a non-identifiable
`s⋆ ∈ S`.

**Formalization Note.** Both clauses are stated: Condition 3 fails, and selectors are not
identifiable from censored data (the negation of Definition 11 for these classes). -/
theorem lemma_C_8 {d : ℕ} (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs)
    (hP : C4Params Xs η R B f₀ Dstar) :
    ¬ Condition3 (c4F Xs B) (c4S Xs η f₀) {Dstar} (c4Q η) ∧
      ¬ SelectorIdentifiable (c4F Xs B) (c4S Xs η f₀) {Dstar} (c4Q η) := by sorry

end SelectionBiasReg
