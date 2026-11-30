-- Prove2me | Theorems.hex_9a.hex_f4.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_pi_inner
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.pi_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:41.303825+00:00
-- url     : https://prove2.me/theorems/9af487e2-6e1b-55e5-b080-5fa54251f421
-- title:
--   Irreducible Presentation: pi inner
-- statement:
--   The Irreducible Presentation construction uses the pi inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L86-L88

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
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
open UniformSpace
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
variable {G : Type} [Group G] (ρ : Representation ℂ G M)
variable (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.pi_inner (g : G) (u v : Hs B hB) : ⟪pi B hB ρ hinv g u, pi B hB ρ hinv g v⟫_ℂ = ⟪u, v⟫_ℂ := by sorry
