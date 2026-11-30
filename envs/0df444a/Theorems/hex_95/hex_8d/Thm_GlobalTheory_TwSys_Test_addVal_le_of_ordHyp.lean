-- Prove2me | Theorems.hex_95.hex_8d.Thm_GlobalTheory_TwSys_Test_addVal_le_of_ordHyp
-- name    : GlobalTheory.TwSys.Test.addVal_le_of_ordHyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:27:57.470628+00:00
-- url     : https://prove2.me/theorems/958d634a-ee69-54d8-a06f-7e19b9dd9978
-- title:
--   Test: add Val le of ord Hyp
-- statement:
--   The Test construction uses the add Val le of ord Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L22-L48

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

theorem GlobalTheory.TwSys.Test.addVal_le_of_ordHyp {l M R v : ℕ} (hl : l ≠ 0) {f : MvPolynomial (Fin R ⊕ Fin R) O}
    (h : OrdHyp O l M R 0 v f) : IsDiscreteValuationRing.addVal O (f.coeff 0) ≤ v := by sorry
