-- Prove2me | Theorems.hex_88.hex_a0.Thm_P2M_GlobalTheory_T_finite_image_of_map_eq_one_on_inf_finiteIndex__f313d5aa8a1c
-- name    : P2M_GlobalTheory_T_finite_image_of_map_eq_one_on_inf_finiteIndex__f313d5aa8a1c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:58.37648+00:00
-- url     : https://prove2.me/theorems/88a006d2-841d-5093-bf84-14e41e43ff09
-- title:
--   P2 M Global Theory T finite image of map eq one on inf finite Index  f313d5aa8a1c: P2 M Global Theory T finite image of map eq one on inf finite Index  f313d5aa8a1c
-- statement:
--   The P2 M Global Theory T finite image of map eq one on inf finite Index  f313d5aa8a1c construction uses the P2 M Global Theory T finite image of map eq one on inf finite Index  f313d5aa8a1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageOfMapEqOneOnInfFiniteIndexStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageOfMapEqOneOnInfFiniteIndexStatement.lean#L10-L11

import Mathlib
import Definitions.hex_50.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageOfMapEqOneOnInfFiniteIndex
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_2a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageOfMapEqOneOnInfFiniteIndexStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_image_of_map_eq_one_on_inf_finiteIndex__f313d5aa8a1c : ∀ (G M : Type) [Group G] [Monoid M] (ρ : G →* M) (I H : Subgroup G), H.FiniteIndex → (∀ σ ∈ I, σ ∈ H → ρ σ = 1) → (ρ '' (I : Set G)).Finite := by sorry

alias «GlobalTheory».«T».«finite_image_of_map_eq_one_on_inf_finiteIndex'» := P2M_GlobalTheory_T_finite_image_of_map_eq_one_on_inf_finiteIndex__f313d5aa8a1c
