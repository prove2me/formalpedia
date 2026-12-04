-- Prove2me | Theorems.hex_a2.hex_e9.Thm_GlobalTheory_PolChar_continuous_finAdeleMap
-- name    : GlobalTheory.PolChar.continuous_finAdeleMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:20:36.514383+00:00
-- url     : https://prove2.me/theorems/a2e987e6-7d38-53f8-9127-ccab5b5a1b2f
-- title:
--   Pol Char: continuous fin Adele Map
-- statement:
--   The Pol Char construction uses the continuous fin Adele Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApplyIdeleMapInfIdeleNegOne.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApplyIdeleMapInfIdeleNegOne.lean#L25-L28

import Mathlib
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_b0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyIdeleMapInfIdeleNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Host GlobalTheory.UnitaryBC GlobalTheory.CuspRep ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory GlobalTheory.PolChar
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]

theorem GlobalTheory.PolChar.continuous_finAdeleMap (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Continuous (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.finiteAdeleMap K L) := by sorry
