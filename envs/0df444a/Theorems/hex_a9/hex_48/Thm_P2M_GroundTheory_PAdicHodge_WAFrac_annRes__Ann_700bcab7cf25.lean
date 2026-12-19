-- Prove2me | Theorems.hex_a9.hex_48.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_annRes__Ann_700bcab7cf25
-- name    : P2M_GroundTheory_PAdicHodge_WAFrac_annRes__Ann_700bcab7cf25
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:09:13.596928+00:00
-- url     : https://prove2.me/theorems/a948d776-3ebc-5505-9906-f223725c69bc
-- title:
--   P2 M Ground Theory PAdic Hodge WAFrac ann Res  Ann 700bcab7cf25: P2 M Ground Theory PAdic Hodge WAFrac ann Res  Ann 700bcab7cf25
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAFrac ann Res  Ann 700bcab7cf25 construction uses the P2 M Ground Theory PAdic Hodge WAFrac ann Res  Ann 700bcab7cf25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L54-L57

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem P2M_GroundTheory_PAdicHodge_WAFrac_annRes__Ann_700bcab7cf25 {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) ≤ ρ0)
    (hs : (σ0 : ℝ) ≤ σ1) (ξ : (𝓣).int) :
    (𝓣).annRes h hs ((𝓣).ξAnn (ρ0 := ρ0) (σ0 := σ0) ξ) = (𝓣).ξAnn ξ := by sorry

alias «GroundTheory».«PAdicHodge».«WAFrac».«annRes_ξAnn» := P2M_GroundTheory_PAdicHodge_WAFrac_annRes__Ann_700bcab7cf25
