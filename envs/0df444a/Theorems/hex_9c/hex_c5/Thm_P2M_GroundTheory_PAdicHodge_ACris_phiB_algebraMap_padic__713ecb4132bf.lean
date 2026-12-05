-- Prove2me | Theorems.hex_9c.hex_c5.Thm_P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf
-- name    : P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:13:59.618829+00:00
-- url     : https://prove2.me/theorems/9cc543d4-c7aa-5ab0-a807-cdcc35172ef6
-- title:
--   P2 M Ground Theory PAdic Hodge ACris phi B algebra Map padic  713ecb4132bf: P2 M Ground Theory PAdic Hodge ACris phi B algebra Map padic  713ecb4132bf
-- statement:
--   The P2 M Ground Theory PAdic Hodge ACris phi B algebra Map padic  713ecb4132bf construction uses the P2 M Ground Theory PAdic Hodge ACris phi B algebra Map padic  713ecb4132bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L65-L67

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)

theorem P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf (q : ℚ_[p]) :
    phiB hε (algebraMap ℚ_[p] (BCris hε) q) = algebraMap ℚ_[p] (BCris hε) q := by sorry

alias «GroundTheory».«PAdicHodge».«ACris».«phiB_algebraMap_padic'» := P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf
