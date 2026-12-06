-- Prove2me | Theorems.hex_d4.hex_ef.Thm_GlobalTheory_finite_image_of_map_eq_one_on_inf_finiteIndex
-- name    : GlobalTheory.finite_image_of_map_eq_one_on_inf_finiteIndex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:12:32.408771+00:00
-- url     : https://prove2.me/theorems/d4ef35c4-12c0-507a-b0eb-1a801f31887a
-- title:
--   Global Theory: finite image of map eq one on inf finite Index
-- statement:
--   The Global Theory construction uses the finite image of map eq one on inf finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageOfMapEqOneOnInfFiniteIndex.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageOfMapEqOneOnInfFiniteIndex.lean#L10-L26

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_50.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageOfMapEqOneOnInfFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.finite_image_of_map_eq_one_on_inf_finiteIndex :
    ∀ (G M : Type) [Group G] [Monoid M] (ρ : G →* M) (I H : Subgroup G), H.FiniteIndex →
      (∀ σ ∈ I, σ ∈ H → ρ σ = 1) → (ρ '' (I : Set G)).Finite := by sorry
