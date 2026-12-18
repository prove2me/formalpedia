-- Prove2me | Theorems.hex_88.hex_a8.Thm_GlobalTheory_DualKer_finite_of_factor
-- name    : GlobalTheory.DualKer.finite_of_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:51:18.249487+00:00
-- url     : https://prove2.me/theorems/88a8e836-c5f7-5c36-bb66-442bdfac5539
-- title:
--   Dual Ker: finite of factor
-- statement:
--   The Dual Ker construction uses the finite of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPoincareLeftKernelTrivialAlgClosed.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPoincareLeftKernelTrivialAlgClosed.lean#L22-L29

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_e5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianVarietyFiniteSubgroupSchemeStatement
import Definitions.hex_f7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleKernelFiniteSubgroupSchemeStatement
import Definitions.hex_8e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubgroupSchemePoincareLeftKernelStatement
import Definitions.hex_bb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelOfLineBundleOfDualPairLeftTrivialStatement
import Definitions.hex_f5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionFiniteSurjectiveAbelianStatement
import Definitions.hex_ed.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareBundleDescendsQuotientFiniteSubgroupStatement
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyTrivialOfQuotientPullbackTrivialStatement
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialAdditiveFamilyKilledByIsogenyStatement
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPoincareLeftKernelTrivialAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualKer

theorem GlobalTheory.DualKer.finite_of_factor {K : Type} [Field K] {N A H : Over (Sp K)} (i : N ⟶ A) (j : H ⟶ A) (z : N ⟶ H)
    (hz : z ≫ j = i) (hi : IsClosedImmersion i.left) (hj : IsClosedImmersion j.left) (hH : IsFinite H.hom) :
    IsFinite N.hom := by sorry
