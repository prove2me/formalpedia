-- Prove2me | Theorems.hex_da.hex_0e.Thm_GlobalTheory_CrisLoc_exists_extension
-- name    : GlobalTheory.CrisLoc.exists_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:09.899542+00:00
-- url     : https://prove2.me/theorems/da0ee2d7-06ec-5e56-88c8-492740e0f10f
-- title:
--   Cris Loc: exists extension
-- statement:
--   The Cris Loc construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisLoc.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisLoc.lean#L58-L61

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsExtensionU
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_19.hex_43.Def_Development_AutomorphicArithmetic_TeichmullerLogarithm_LogQuot
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Theorems.hex_15.hex_e2.Thm_CrisExtension_Bridge_CrisLoc_exists_extension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrisLoc
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CrisLoc.exists_extension (e : Per.Fl l) (he : e.untilt = 1) (hne : e ≠ 1) {R : Type*} [CommRing R]
    (g : Per.Acris l →+* R) (hg : IsUnit (g (algebraMap (Per.Ainf l) (Per.Acris l) (Per.tm e - 1)))) :
    ∃ F : Per.Bcris l →+* R, ∀ x : Per.Acris l, F (algebraMap _ _ x) = g x := by sorry
