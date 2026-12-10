-- Prove2me | Theorems.hex_c0.hex_d2.Thm_P2M_GlobalTheory_Proof_AbelianDeRhamFreeOfHodge_extSqEquiv__Multi_49b930460754
-- name    : P2M_GlobalTheory_Proof_AbelianDeRhamFreeOfHodge_extSqEquiv__Multi_49b930460754
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:28:22.700611+00:00
-- url     : https://prove2.me/theorems/c0d21b77-5706-5944-ab6b-31474ed70d87
-- title:
--   P2 M Global Theory Proof Abelian De Rham Free Of Hodge ext Sq Equiv  Multi 49b930460754: P2 M Global Theory Proof Abelian De Rham Free Of Hodge ext Sq Equiv  Multi 49b930460754
-- statement:
--   The P2 M Global Theory Proof Abelian De Rham Free Of Hodge ext Sq Equiv  Multi 49b930460754 construction uses the P2 M Global Theory Proof Abelian De Rham Free Of Hodge ext Sq Equiv  Multi 49b930460754 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDeRhamFreeOfCrystallineComparison.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDeRhamFreeOfCrystallineComparison.lean#L24-L31

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparison
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.AbelianDeRhamFreeOfHodge

theorem P2M_GlobalTheory_Proof_AbelianDeRhamFreeOfHodge_extSqEquiv__Multi_49b930460754 {R : Type} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (E : M ≃ₗ[R] N) (a b : M) :
    extSqEquiv E (exteriorPower.ιMulti R 2 ![a, b]) = exteriorPower.ιMulti R 2 ![E a, E b] := by sorry

alias «GlobalTheory».«Proof».«AbelianDeRhamFreeOfHodge».«extSqEquiv_ιMulti» := P2M_GlobalTheory_Proof_AbelianDeRhamFreeOfHodge_extSqEquiv__Multi_49b930460754
