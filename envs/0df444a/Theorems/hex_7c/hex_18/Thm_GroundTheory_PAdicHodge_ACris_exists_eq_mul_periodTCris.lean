-- Prove2me | Theorems.hex_7c.hex_18.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_mul_periodTCris
-- name    : GroundTheory.PAdicHodge.ACris.exists_eq_mul_periodTCris
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:07:24.270138+00:00
-- url     : https://prove2.me/theorems/7c184afd-ef67-5640-84a8-f4ac2730ee11
-- title:
--   ACris: exists eq mul period TCris
-- statement:
--   The ACris construction uses the exists eq mul period TCris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L120-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L120-L157

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000

theorem GroundTheory.PAdicHodge.ACris.exists_eq_mul_periodTCris {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) {y : BCris hε}
    (hφ : phiB hε y = (p : BCris hε) * y) {b : 𝔹} (hιy : iotaB hε hζ y = algebraMap 𝔹 𝔹dR b)
    (hθb : thetaAlgHom p b = 0) :
    ∃ l : ℚ_[p], y = algebraMap ℚ_[p] (BCris hε) l * periodTCris hε := by sorry
