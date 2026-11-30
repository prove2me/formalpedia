-- Prove2me | Theorems.hex_cb.hex_b9.Thm_GlobalTheory_RatDenAwayP_val_le_one
-- name    : GlobalTheory.RatDenAwayP.val_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:13.183124+00:00
-- url     : https://prove2.me/theorems/cbb99a52-3f58-59e6-905e-2efa5719bd33
-- title:
--   Rat Den Away P: val le one
-- statement:
--   The Rat Den Away P construction uses the val le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAway.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAway.lean#L10-L15

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_27.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAway
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.RatDenAwayP

theorem GlobalTheory.RatDenAwayP.val_le_one (p : ℕ) (q : ℚ) (h : algebraMap ℚ (AfP p) q ∈ LevelExists.intAfP p) (v : AwayP p) :
    v.1.valuation ℚ q ≤ 1 := by sorry
