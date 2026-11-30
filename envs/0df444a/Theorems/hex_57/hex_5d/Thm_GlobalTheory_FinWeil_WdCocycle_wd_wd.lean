-- Prove2me | Theorems.hex_57.hex_5d.Thm_GlobalTheory_FinWeil_WdCocycle_wd_wd
-- name    : GlobalTheory.FinWeil.WdCocycle.wd_wd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:57:50.06822+00:00
-- url     : https://prove2.me/theorems/575dee3a-a027-5351-8957-1fc9d301e4a0
-- title:
--   Wd Cocycle: wd wd
-- statement:
--   The Wd Cocycle construction uses the wd wd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdmissibleAtOfIrreducibleTame.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdmissibleAtOfIrreducibleTame.lean#L28-L61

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

theorem GlobalTheory.FinWeil.WdCocycle.wd_wd (x y : VC D N N') (F : VC D N N' → ℂ) :
    Wd D T x (Wd D T y F) = ee (-(w0 D * Hf D T x y).im) • Wd D T (x + y) F := by sorry
