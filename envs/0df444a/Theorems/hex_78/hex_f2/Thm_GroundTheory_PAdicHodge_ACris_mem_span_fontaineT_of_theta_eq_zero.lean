-- Prove2me | Theorems.hex_78.hex_f2.Thm_GroundTheory_PAdicHodge_ACris_mem_span_fontaineT_of_theta_eq_zero
-- name    : GroundTheory.PAdicHodge.ACris.mem_span_fontaineT_of_theta_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:58:49.969052+00:00
-- url     : https://prove2.me/theorems/78f20fff-9093-540e-afdd-afa9c0a2842c
-- title:
--   ACris: mem span fontaine T of theta eq zero
-- statement:
--   The ACris construction uses the mem span fontaine T of theta eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqSurj.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqSurj.lean#L160-L163

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hζ

theorem GroundTheory.PAdicHodge.ACris.mem_span_fontaineT_of_theta_eq_zero {r : 𝔹} (hr : θdR r = 0) :
    r ∈ Ideal.span {fontaineT ε hε} := by sorry
