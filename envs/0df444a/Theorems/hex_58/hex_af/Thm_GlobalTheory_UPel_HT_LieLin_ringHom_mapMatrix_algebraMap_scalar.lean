-- Prove2me | Theorems.hex_58.hex_af.Thm_GlobalTheory_UPel_HT_LieLin_ringHom_mapMatrix_algebraMap_scalar
-- name    : GlobalTheory.UPel.HT.LieLin.ringHom_mapMatrix_algebraMap_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:58:10.076709+00:00
-- url     : https://prove2.me/theorems/58af50bc-23a8-5098-977a-63a0362c0031
-- title:
--   Lie Lin: ring Hom map Matrix algebra Map scalar
-- statement:
--   The Lie Lin construction uses the ring Hom map Matrix algebra Map scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzLieConditionModuleIffIdealLeKer.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzLieConditionModuleIffIdealLeKer.lean#L11-L15

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_54.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenDecompositionIffShiftedProductsKillComaximaStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzLieConditionModuleIffIdealLeKer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
open Matrix

theorem GlobalTheory.UPel.HT.LieLin.ringHom_mapMatrix_algebraMap_scalar {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) {n : ℕ} (x : B) :
    f.mapMatrix (algebraMap B (Matrix (Fin n) (Fin n) B) x) = algebraMap T (Matrix (Fin n) (Fin n) T) (f x) := by sorry
