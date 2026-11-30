-- Prove2me | Theorems.hex_6c.hex_01.Thm_PositivityTheory_HtPt_Famproj_eigProj_dual
-- name    : PositivityTheory.HtPt.Famproj.eigProj_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:50.603305+00:00
-- url     : https://prove2.me/theorems/6c01bd1f-f78e-5383-8de1-402d2130dd37
-- title:
--   Famproj: eig Proj dual
-- statement:
--   The Famproj construction uses the eig Proj dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L426-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L426-L430

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT

theorem PositivityTheory.HtPt.Famproj.eigProj_dual {Ω L : Type} [Field Ω] [AddCommGroup L] [Module Ω L] {E : Type} [Field E] [NumberField E]
    (ρ : 𝓞 E →+* Module.End Ω L) (ρ' : 𝓞 E →+* Module.End Ω (Module.Dual Ω L))
    (h : ∀ a w, ρ' a w = w ∘ₗ ρ a) (σ : E →+* Ω) (w : Module.Dual Ω L) (e : L) :
    eigProj ρ' σ w e = w (eigProj ρ σ e) := by sorry
