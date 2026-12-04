-- Prove2me | Theorems.hex_cd.hex_e7.Thm_GlobalTheory_PsCo_PcdSFB_profile_cont
-- name    : GlobalTheory.PsCo.PcdSFB.profile_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:44.053969+00:00
-- url     : https://prove2.me/theorems/cde73c7b-e3e6-555f-9668-6fffc8f4054a
-- title:
--   Pcd SFB: profile cont
-- statement:
--   The Pcd SFB construction uses the profile cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L203-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L203-L204

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB

theorem GlobalTheory.PsCo.PcdSFB.profile_cont {N : ℕ} {G : ℝ → ℝ} (hG : IsProfile N G) (k : ℕ) : Continuous (iteratedDeriv k G) := by sorry
