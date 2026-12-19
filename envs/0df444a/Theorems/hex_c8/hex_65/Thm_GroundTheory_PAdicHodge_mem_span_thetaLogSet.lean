-- Prove2me | Theorems.hex_c8.hex_65.Thm_GroundTheory_PAdicHodge_mem_span_thetaLogSet
-- name    : GroundTheory.PAdicHodge.mem_span_thetaLogSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:59:48.05843+00:00
-- url     : https://prove2.me/theorems/c8659cae-d214-54e8-9040-c7a37add8a02
-- title:
--   PAdic Hodge: mem span theta Log Set
-- statement:
--   The PAdic Hodge construction uses the mem span theta Log Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L295-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L295-L345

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

theorem GroundTheory.PAdicHodge.mem_span_thetaLogSet [FiniteDimensional ℚ_[p] K] {k : PadicAlgCl p} (hk : k ∈ K) :
    k ∈ Submodule.span ℚ_[p] (thetaLogSet K) := by sorry
