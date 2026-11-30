-- Prove2me | Theorems.hex_ce.hex_89.Thm_DiscreteGroups_sglob_LConv_alt_star_eq
-- name    : DiscreteGroups.sglob.LConv.alt_star_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:20:28.188201+00:00
-- url     : https://prove2.me/theorems/ce89bc1c-e9eb-5f56-b2a3-0eb6a05fde84
-- title:
--   LConv: alt star eq
-- statement:
--   The LConv construction uses the alt star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvAltA.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvAltA.lean#L38-L48

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_a7.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvAltA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv

theorem DiscreteGroups.sglob.LConv.alt_star_eq {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hπ : ∀ g x, ‖π g x‖ = ‖x‖) (g : G) : star (π g) = π g⁻¹ := by sorry
