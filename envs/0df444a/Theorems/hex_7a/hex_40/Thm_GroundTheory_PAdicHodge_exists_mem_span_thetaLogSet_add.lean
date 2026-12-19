-- Prove2me | Theorems.hex_7a.hex_40.Thm_GroundTheory_PAdicHodge_exists_mem_span_thetaLogSet_add
-- name    : GroundTheory.PAdicHodge.exists_mem_span_thetaLogSet_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:58:49.696657+00:00
-- url     : https://prove2.me/theorems/7a40fffb-30f1-5e8a-8fbf-5ef82489af7f
-- title:
--   PAdic Hodge: exists mem span theta Log Set add
-- statement:
--   The PAdic Hodge construction uses the exists mem span theta Log Set add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L224-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L224-L293

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K}

theorem GroundTheory.PAdicHodge.exists_mem_span_thetaLogSet_add [FiniteDimensional ℚ_[p] K] {β : PadicAlgCl p} (hβ : β ∈ K)
    (hβ1 : ‖β‖ ≤ 1) : ∃ v ∈ Submodule.span ℚ_[p] (thetaLogSet K), ∃ β' ∈ K, ‖β'‖ ≤ 1 ∧
      β = v + (p : PadicAlgCl p) * β' := by sorry
