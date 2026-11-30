-- Prove2me | Theorems.hex_bf.hex_a0.Thm_PositivityTheory_HtPt_Famproj_nonempty_equiv_dual
-- name    : PositivityTheory.HtPt.Famproj.nonempty_equiv_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:59.161311+00:00
-- url     : https://prove2.me/theorems/bfa07a78-e3a6-5216-90eb-269f6ea65668
-- title:
--   Famproj: nonempty equiv dual
-- statement:
--   The Famproj construction uses the nonempty equiv dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L432-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L432-L477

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

theorem PositivityTheory.HtPt.Famproj.nonempty_equiv_dual {A Ω L : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup L] [Module Ω L]
    {E : Type} [Field E] [NumberField E] (ρ : 𝓞 E →+* Module.End Ω L) (ρ' : 𝓞 E →+* Module.End Ω (Module.Dual Ω L))
    (h : ∀ a w, ρ' a w = w ∘ₗ ρ a) (σ : E →+* Ω) (X : Submodule A (Module.Dual Ω L)) (W : Submodule Ω L)
    (hW : W = eigSp ρ σ) :
    Nonempty (eigQuot ρ' σ X ≃ₗ[A] X.map (W.dualRestrict.restrictScalars A)) := by sorry
