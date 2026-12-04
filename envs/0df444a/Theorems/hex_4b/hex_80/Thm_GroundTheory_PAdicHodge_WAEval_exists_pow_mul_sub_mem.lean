-- Prove2me | Theorems.hex_4b.hex_80.Thm_GroundTheory_PAdicHodge_WAEval_exists_pow_mul_sub_mem
-- name    : GroundTheory.PAdicHodge.WAEval.exists_pow_mul_sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:08:48.191943+00:00
-- url     : https://prove2.me/theorems/4b80ba47-ee18-5a7f-beb6-d4c51421e1f8
-- title:
--   WAEval: exists pow mul sub mem
-- statement:
--   The WAEval construction uses the exists pow mul sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L669-L695
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L669-L695

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.WAEval.exists_pow_mul_sub_mem (hρ : (p : ℝ)⁻¹ < ρ) (m : ℕ) :
    ∀ w : (𝓣).RobbaExt ρ, (𝓣).extNorm ρ (inversePRadius p hρ) w ≤ 1 →
      ∃ y : AInf ℂ_[p] p, (p : (𝓣).RobbaExt ρ) ^ m * w - awayToExt p ρ (algebraMap _ 𝔸 y) ∈
        Ideal.span {(𝓣).ξExt (xi p) ρ} ^ (m + 1) := by sorry
