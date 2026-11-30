-- Prove2me | Theorems.hex_9c.hex_ff.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_closure_top
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.closure_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:24.962769+00:00
-- url     : https://prove2.me/theorems/9cff37eb-49ab-5f43-881a-9ee5b805a79f
-- title:
--   Irreducible Presentation: closure top
-- statement:
--   The Irreducible Presentation construction uses the closure top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrr.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrr.lean#L14-L46

import Definitions.hex_85.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrAvg
import Definitions.hex_0c.hex_05.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M] (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
variable {G : Type} [Group G] (ρ : Representation ℂ G M) (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
include hinv

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.closure_top (hext : IsExtremeForm ρ B) (Z : Submodule ℂ M) (hZ : ∀ g, ∀ z ∈ Z, ρ g z ∈ Z)
    (z₀ : M) (hz₀ : z₀ ∈ Z) (hne : B z₀ z₀ ≠ 0) (y : Hs B hB) :
    y ∈ (Z.map (iota B hB)).topologicalClosure := by sorry
