-- Prove2me | Theorems.hex_55.hex_ce.Thm_GlobalTheory_TwSys_Test_not_ordHyp_X
-- name    : GlobalTheory.TwSys.Test.not_ordHyp_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:38.952234+00:00
-- url     : https://prove2.me/theorems/55ce5b06-8a74-566e-a8f9-27a640f44fb6
-- title:
--   Test: not ord Hyp X
-- statement:
--   The Test construction uses the not ord Hyp X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L50-L53

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_1b.hex_29.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisExportOfMatrixDetBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.Test
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.TwSys.Test.not_ordHyp_X {l M v : ℕ} (hl : l ≠ 0) : ¬ OrdHyp O l M 1 0 v (MvPolynomial.X (Sum.inr 0)) := by sorry
