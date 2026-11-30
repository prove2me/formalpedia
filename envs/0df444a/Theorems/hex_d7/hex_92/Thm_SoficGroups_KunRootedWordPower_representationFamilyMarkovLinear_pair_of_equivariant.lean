-- Prove2me | Theorems.hex_d7.hex_92.Thm_SoficGroups_KunRootedWordPower_representationFamilyMarkovLinear_pair_of_equivariant
-- name    : SoficGroups.KunRootedWordPower.representationFamilyMarkovLinear_pair_of_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:26.206993+00:00
-- url     : https://prove2.me/theorems/d7927b05-5bce-4711-ac52-df4126c7e9c1
-- title:
--   SoficGroups.KunRootedWordPower.representationFamilyMarkovLinear_pair_of_equivariant
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunRootedWordPower
open Filter Topology
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise
universe u v w

theorem SoficGroups.KunRootedWordPower.representationFamilyMarkovLinear_pair_of_equivariant
    {G ι H : Type*} [Group G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SoficGroups.UnitaryRepresentation G H)
    (s : ι → G) (v : G × G → H)
    (hequivariant : ∀ a g h : G,
      π a (v (g, h)) = v (a * g, a * h))
    (q : G × G) :
    representationFamilyMarkovLinear π s (v q) =
      pairedWordAverage s v 1 q := by sorry
