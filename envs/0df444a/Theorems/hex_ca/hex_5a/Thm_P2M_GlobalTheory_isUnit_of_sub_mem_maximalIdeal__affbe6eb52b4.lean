-- Prove2me | Theorems.hex_ca.hex_5a.Thm_P2M_GlobalTheory_isUnit_of_sub_mem_maximalIdeal__affbe6eb52b4
-- name    : P2M_GlobalTheory_isUnit_of_sub_mem_maximalIdeal__affbe6eb52b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:53:44.058336+00:00
-- url     : https://prove2.me/theorems/ca5acec3-5279-5bce-8dfa-f0debee2f7bf
-- title:
--   P2 M Global Theory is Unit of sub mem maximal Ideal  affbe6eb52b4: P2 M Global Theory is Unit of sub mem maximal Ideal  affbe6eb52b4
-- statement:
--   The P2 M Global Theory is Unit of sub mem maximal Ideal  affbe6eb52b4 construction uses the P2 M Global Theory is Unit of sub mem maximal Ideal  affbe6eb52b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingFixedFieldInertia.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingFixedFieldInertia.lean#L17-L24

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_ea.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingFixedFieldInertia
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
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory

theorem P2M_GlobalTheory_isUnit_of_sub_mem_maximalIdeal__affbe6eb52b4 {A : Type*} [CommRing A] [IsLocalRing A] {x y : A}
    (h : x - y ∈ maximalIdeal A) (hy : IsUnit y) : IsUnit x := by sorry

alias «GlobalTheory».«isUnit_of_sub_mem_maximalIdeal'» := P2M_GlobalTheory_isUnit_of_sub_mem_maximalIdeal__affbe6eb52b4
