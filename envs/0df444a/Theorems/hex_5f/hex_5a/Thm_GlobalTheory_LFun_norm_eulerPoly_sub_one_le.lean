-- Prove2me | Theorems.hex_5f.hex_5a.Thm_GlobalTheory_LFun_norm_eulerPoly_sub_one_le
-- name    : GlobalTheory.LFun.norm_eulerPoly_sub_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:21:55.898627+00:00
-- url     : https://prove2.me/theorems/5f5aaa71-70e5-5c55-af80-ae0546a809b1
-- title:
--   LFun: norm euler Poly sub one le
-- statement:
--   The LFun construction uses the norm euler Poly sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L57-L75

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)

theorem GlobalTheory.LFun.norm_eulerPoly_sub_one_le {B : Multiset ℂˣ} {x : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1)
    (h : ∀ b ∈ B, ‖(b : ℂ) * x‖ ≤ y) : ‖eulerPoly B x - 1‖ ≤ (2 ^ B.card - 1) * y := by sorry
