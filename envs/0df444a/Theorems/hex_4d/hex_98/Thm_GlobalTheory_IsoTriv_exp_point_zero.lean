-- Prove2me | Theorems.hex_4d.hex_98.Thm_GlobalTheory_IsoTriv_exp_point_zero
-- name    : GlobalTheory.IsoTriv.exp_point_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:25:52.558165+00:00
-- url     : https://prove2.me/theorems/4d987e9f-d65d-54ac-8136-fcc8523ac8f8
-- title:
--   Iso Triv: exp point zero
-- statement:
--   The Iso Triv construction uses the exp point zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmSumIntegralAdditive.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmSumIntegralAdditive.lean#L13-L32

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_e2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmSumIntegralAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.LawLog

theorem GlobalTheory.IsoTriv.exp_point_zero {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ} (G : LogFGL v d)
    (σ : Type) : expPt G (0 : Fin d → MvPowerSeries σ C) = 0 := by sorry
