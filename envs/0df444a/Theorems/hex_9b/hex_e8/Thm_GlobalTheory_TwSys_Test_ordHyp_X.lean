-- Prove2me | Theorems.hex_9b.hex_e8.Thm_GlobalTheory_TwSys_Test_ordHyp_X
-- name    : GlobalTheory.TwSys.Test.ordHyp_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:22:48.707503+00:00
-- url     : https://prove2.me/theorems/9be83bb1-7531-439f-9373-073a32d36c52
-- title:
--   Test: ord Hyp X
-- statement:
--   The Test construction uses the ord Hyp X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L14-L20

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

theorem GlobalTheory.TwSys.Test.ordHyp_X (l M : ℕ) :
    OrdHyp O l M 1 1 0 (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)) := by sorry
