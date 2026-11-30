-- Prove2me | Theorems.hex_bd.hex_fd.Thm_GlobalTheory_FinWeil_WdCocycle_hf_add_right
-- name    : GlobalTheory.FinWeil.WdCocycle.hf_add_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:15:16.675965+00:00
-- url     : https://prove2.me/theorems/bdfd72e8-02c4-5635-aeae-55760a15395d
-- title:
--   Wd Cocycle: hf add right
-- statement:
--   The Wd Cocycle construction uses the hf add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdmissibleAtOfIrreducibleTame.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdmissibleAtOfIrreducibleTame.lean#L19-L20

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_07.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleAtOfIrreducibleTame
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
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.WdCocycle
variable {D : D7} {T : Tor D} {N N' : ℕ}

theorem GlobalTheory.FinWeil.WdCocycle.hf_add_right (x y z : VC D N N') : Hf D T x (y + z) = Hf D T x y + Hf D T x z := by sorry
