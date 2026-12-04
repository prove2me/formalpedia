-- Prove2me | Theorems.hex_c6.hex_b4.Thm_GlobalTheory_IdeleNormChar_mem_normGroup_iff_everywhereNorm
-- name    : GlobalTheory.IdeleNormChar.mem_normGroup_iff_everywhereNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:50:06.895478+00:00
-- url     : https://prove2.me/theorems/c6b451b6-706a-57ce-b48d-d809e742a360
-- title:
--   Idele Norm Char: mem norm Group iff everywhere Norm
-- statement:
--   The Idele Norm Char construction uses the mem norm Group iff everywhere Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormGroupIffEverywhereNorm.lean#L86-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormGroupIffEverywhereNorm.lean#L86-L121

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1e.hex_79.Def_Formalism_UnipotentAdelicQuotients_GlobalNormIndexTwo
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_74.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNorm
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.IdeleNormChar
open GlobalTheory.QuadSymbol
variable {K : Type} [Field K] [NumberField K]
variable (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
omit [NumberField L]

theorem GlobalTheory.IdeleNormChar.mem_normGroup_iff_everywhereNorm (a : (AdeleRing (𝓞 K) K)ˣ) :
    a ∈ normGroup K L (AdeleRing (𝓞 K) K) ↔ EverywhereNorm K L (finComp a) (infComp a) := by sorry
