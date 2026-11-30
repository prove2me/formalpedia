-- Prove2me | Theorems.hex_a8.hex_f4.Thm_GlobalTheory_Harm_eval_rowAdd
-- name    : GlobalTheory.Harm.eval_rowAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:30:52.664808+00:00
-- url     : https://prove2.me/theorems/a8f45248-7b76-4a36-8b9d-7c67d9b3c9aa
-- title:
--   Harm: eval row Add
-- statement:
--   The Harm construction uses the eval row Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L125-L135

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.eval_rowAdd [DecidableEq T] (z : Var T p q κ → R) (t : T) (r r' : Fin p ⊕ Fin q) (s : R)
    (P : Poly R T p q κ) :
    eval z (rowAdd t r r' s P) =
      eval (fun v => z v + if v.1 = t ∧ v.2.1 = r' then s * z (t, r, v.2.2) else 0) P := by sorry
