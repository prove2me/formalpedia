-- Prove2me | Theorems.hex_56.hex_ee.Thm_GroundTheory_PAdicHodge_WABridge_exists_eq_pow_mul_of_gn_le
-- name    : GroundTheory.PAdicHodge.WABridge.exists_eq_pow_mul_of_gn_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:32.356518+00:00
-- url     : https://prove2.me/theorems/56eeaf00-4207-5542-ab9c-aa3c7f6f39d1
-- title:
--   WABridge: exists eq pow mul of gn le
-- statement:
--   The WABridge construction uses the exists eq pow mul of gn le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L73-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L73-L121

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.WABridge.exists_eq_pow_mul_of_gn_le (k : ℕ) : ∀ x : AInf ℂ_[p] p,
    gn ℂ_[p] p (radA p) (algebraMap _ 𝔸 x) ≤ radA p ^ k →
      ∃ c ∈ ACrisZero ℂ_[p] p, algebraMap _ 𝔸 x = (p : 𝔸) ^ k * c := by sorry
