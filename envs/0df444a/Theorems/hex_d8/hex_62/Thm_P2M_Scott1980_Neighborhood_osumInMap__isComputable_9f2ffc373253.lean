-- Prove2me | Theorems.hex_d8.hex_62.Thm_P2M_Scott1980_Neighborhood_osumInMap__isComputable_9f2ffc373253
-- name    : P2M_Scott1980_Neighborhood_osumInMap__isComputable_9f2ffc373253
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:57.901961+00:00
-- url     : https://prove2.me/theorems/d8627be0-debf-5be3-b816-914205fb1851
-- title:
--   P2 M Scott1980 Neighborhood osum In Map  is Computable 9f2ffc373253: P2 M Scott1980 Neighborhood osum In Map  is Computable 9f2ffc373253
-- statement:
--   **`in₀` is computable.** `X⁰ₙ (in₀) (osumEnum m)` decodes to: `m` a proper left copy with
--   `X⁰ₙ ⊆ X⁰_{m.2}`, or `m` the master (`inj₀` of a proper neighbourhood always sits under the master);
--   the proper-right case is impossible (`inj₀` of a nonempty set is not `⊆ inj₁`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1189-L1219
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1189-L1219

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  (h₀ : ∀ X, V₀.mem X → X.Nonempty) (h₁ : ∀ Y, V₁.mem Y → Y.Nonempty)
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable {h₀ h₁}
variable (P₀ P₁)

theorem P2M_Scott1980_Neighborhood_osumInMap__isComputable_9f2ffc373253 :
    IsComputableMapS P₀.toScott (osumPresentation h₀ h₁ (P₀ := P₀) (P₁ := P₁)) osumInMap₀ := by sorry

alias «Scott1980».«Neighborhood».«osumInMap₀_isComputable» := P2M_Scott1980_Neighborhood_osumInMap__isComputable_9f2ffc373253
