-- Prove2me | Theorems.hex_8b.hex_3d.Thm_GlobalTheory_PairLift_FromSigned_gap_bound
-- name    : GlobalTheory.PairLift.FromSigned.gap_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:45:14.00003+00:00
-- url     : https://prove2.me/theorems/8b3d02c0-8417-5637-a5eb-e53560c79466
-- title:
--   From Signed: gap bound
-- statement:
--   The From Signed construction uses the gap bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean#L20-L50

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.FromSigned

theorem GlobalTheory.PairLift.FromSigned.gap_bound {n m N : ℕ} (hm : 2 * m ≤ n) (hn : n ≤ N) (hN : 1800 < N) :
    120 * (n : ℝ) * ((m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (N : ℝ) ^ 3 := by sorry
