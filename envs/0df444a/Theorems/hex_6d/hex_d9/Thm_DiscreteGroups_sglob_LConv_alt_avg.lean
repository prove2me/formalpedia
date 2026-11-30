-- Prove2me | Theorems.hex_6d.hex_d9.Thm_DiscreteGroups_sglob_LConv_alt_avg
-- name    : DiscreteGroups.sglob.LConv.alt_avg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:20:26.585866+00:00
-- url     : https://prove2.me/theorems/6dd9afe8-a14f-50a6-ac2d-2c3c931b8d72
-- title:
--   LConv: alt avg
-- statement:
--   The LConv construction uses the alt avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvAltA.lean#L50-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvAltA.lean#L50-L94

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

theorem DiscreteGroups.sglob.LConv.alt_avg {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    (hKc : IsCompact (K : Set G)) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (e : H →L[ℂ] H) (heK : ∀ κ ∈ K, e * π κ = e)
    (hfix : ∀ x, (∀ κ ∈ K, π κ x = x) → e x = x)
    (Z : Submodule ℂ (H →L[ℂ] H)) (hZ : ∀ κ ∈ K, ∀ z ∈ Z, π κ * z ∈ Z)
    (y : H →L[ℂ] H) (hy : y ∈ Z) (U : Subgroup G) (hUo : IsOpen (U : Set G)) (hU : ∀ u ∈ U, π u * y = y) :
    e * y ∈ Z := by sorry
