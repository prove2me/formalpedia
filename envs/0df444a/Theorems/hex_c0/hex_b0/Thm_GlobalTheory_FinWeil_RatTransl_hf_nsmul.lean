-- Prove2me | Theorems.hex_c0.hex_b0.Thm_GlobalTheory_FinWeil_RatTransl_hf_nsmul
-- name    : GlobalTheory.FinWeil.RatTransl.hf_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:41:33.551313+00:00
-- url     : https://prove2.me/theorems/c0b0cb64-1cc7-5e47-a952-117094e9622c
-- title:
--   Rat Transl: hf nsmul
-- statement:
--   The Rat Transl construction uses the hf nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilOperatorRationalTranslateMemThetaFunctions.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilOperatorRationalTranslateMemThetaFunctions.lean#L19-L23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_8c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticePropertiesStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.RatTransl
variable {D : D7} {T : Tor D} {N N' : ℕ}

theorem GlobalTheory.FinWeil.RatTransl.hf_nsmul (n : ℕ) (x z : VC D N N') : Hf D T (n • x) z = Hf D T x (n • z) := by sorry
