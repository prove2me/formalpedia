-- Prove2me | Theorems.hex_8b.hex_00.Thm_GroundTheory_PAdicHodge_ACris_exists_iota_eq_mul_fontaineT
-- name    : GroundTheory.PAdicHodge.ACris.exists_iota_eq_mul_fontaineT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:22:08.578489+00:00
-- url     : https://prove2.me/theorems/8b002481-b82b-5740-adce-cc3640995fd0
-- title:
--   ACris: exists iota eq mul fontaine T
-- statement:
--   The ACris construction uses the exists iota eq mul fontaine T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L245-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L245-L262

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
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
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.exists_iota_eq_mul_fontaineT {D : ACris ℂ_[p] p} (hφ : phi ℂ_[p] p D = (p : ACris ℂ_[p] p) * D)
    (hθ : theta ℂ_[p] p D = 0) :
    ∃ q : ℚ_[p], iota ℂ_[p] p D =
      algebraMap ℚ_[p] (BDeRhamPlus (normInteger ℂ_[p]) p) q * fontaineT (epsilon p) (untilt_epsilon) := by sorry
