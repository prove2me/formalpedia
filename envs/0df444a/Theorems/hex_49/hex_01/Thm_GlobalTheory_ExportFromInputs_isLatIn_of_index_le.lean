-- Prove2me | Theorems.hex_49.hex_01.Thm_GlobalTheory_ExportFromInputs_isLatIn_of_index_le
-- name    : GlobalTheory.ExportFromInputs.isLatIn_of_index_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:36:00.826802+00:00
-- url     : https://prove2.me/theorems/4901439d-a628-416d-afc6-a28db2c1a9cb
-- title:
--   Export From Inputs: is Lat In of index le
-- statement:
--   The Export From Inputs construction uses the is Lat In of index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L164-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean#L164-L219

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs

theorem GlobalTheory.ExportFromInputs.isLatIn_of_index_le {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W]
    [Module R W] (l : ℕ) (hl0 : (l : R) ≠ 0) (hl : ¬ IsUnit (l : R)) {V B T : Submodule R W} {C : ℝ}
    (hB : IsLatIn B V) (hfg : T.FG) (hle : T ≤ V) (H : ∀ T', IsLatIn T' V → T ≤ T' → sIdx l B T' ≤ C) :
    IsLatIn T V := by sorry
