-- Prove2me | Theorems.hex_bc.hex_3c.Thm_GlobalTheory_Chamber_gamP_ne_zero_wt_mul_rt_nonpos
-- name    : GlobalTheory.Chamber.gamP_ne_zero_wt_mul_rt_nonpos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:14:52.138021+00:00
-- url     : https://prove2.me/theorems/bc3c1606-f916-4070-b9bf-dc433412d11d
-- title:
--   Chamber: gam P ne zero wt mul rt nonpos
-- statement:
--   The Chamber construction uses the gam P ne zero wt mul rt nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaFunctionBoundedSupport.lean#L13-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaFunctionBoundedSupport.lean#L13-L81

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Chamber
variable {k : ℕ}

theorem GlobalTheory.Chamber.gamP_ne_zero_wt_mul_rt_nonpos {P R : Finset (SV k)} {Y H : A0 k} (hg : gamP P R Y H ≠ 0) {u : SV k}
    (hu : u ∈ P \ R) : ⟪wt R u, H - Y⟫_ℝ * ⟪rt P u, H⟫_ℝ ≤ 0 := by sorry
