-- Prove2me | Theorems.hex_8f.hex_91.Thm_GlobalTheory_PadicPlaceBound_smallIdeal_isPrime
-- name    : GlobalTheory.PadicPlaceBound.smallIdeal_isPrime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:10:07.514354+00:00
-- url     : https://prove2.me/theorems/8f91d7af-3797-5d1a-be8e-66a502739e42
-- title:
--   Padic Place Bound: small Ideal is Prime
-- statement:
--   The Padic Place Bound construction uses the small Ideal is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfValuationLeOne.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfValuationLeOne.lean#L41-L51

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.PadicPlaceBound
open IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.PadicPlaceBound.smallIdeal_isPrime {C : Type} [NormedField C] [IsUltrametricDist C] (φ : K →+* C) :
    (smallIdeal φ).IsPrime := by sorry
