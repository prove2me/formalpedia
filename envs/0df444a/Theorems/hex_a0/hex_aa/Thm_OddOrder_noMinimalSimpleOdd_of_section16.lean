-- Prove2me | Theorems.hex_a0.hex_aa.Thm_OddOrder_noMinimalSimpleOdd_of_section16
-- name    : OddOrder.noMinimalSimpleOdd_of_section16
-- status  : Proved
-- author  : @burkh4rt
-- created : 2026-11-12T17:43:30.36065+00:00
-- url     : https://prove2.me/theorems/a0aa747e-83dc-4088-8ccf-611334eccbcf
-- title:
--   No minimal simple group of odd order satisfies the Section 16 hypotheses (final contradiction)
-- statement:
--   Let $G$ be a finite group. Suppose $G$ is a minimal simple group of odd order (`IsMinimalSimpleOdd G`), no maximal subgroup of $G$ is of type V, the noncoherence refuter `H0CNoncoherenceRefuter G` holds, and `hyp : Peterfalvi.S16.Hypothesis (G := G)` is a Peterfalvi Section 16 hypothesis for $G$. Then
--   $$\text{False}.$$
--
--   This is the final contradiction bridge: from the minimal-counterexample hypotheses of Bender--Glauberman and the Peterfalvi Section 16 hypotheses, Appendix C of Bender--Glauberman (Theorem C) completes the contradiction.
--
--   **Formalization Note** `IsMinimalSimpleOdd G` bundles: $|G|$ odd, $G$ simple, $G$ not solvable, and every proper subgroup solvable. `IsTypeV`, `H0CNoncoherenceRefuter` and `S16.Hypothesis` are project definitions encoding the corresponding notions from Peterfalvi's text.
-- source:
--   Yawara Ishida, Lean 4 formalization of the Feit–Thompson (odd order) theorem, github.com/yawara/odd-order @ 20a6fccbb63c (Apache-2.0), https://github.com/yawara/odd-order/blob/20a6fccbb63c0b138acda9f7fafd798c42f9441b/OddOrder/FeitThompsonSection16Core.lean#L60-L68

import Definitions.hex_53.hex_99.Def_OddOrder_BG_AppC_LemmaC3_Step4Capstone
import Definitions.hex_7b.hex_26.Def_OddOrder_BG_AppC_FrobeniusClassSum
import Definitions.hex_c0.hex_98.Def_OddOrder_Peterfalvi_S16_NonExistenceG_SubgroupL
import Definitions.hex_d0.hex_71.Def_OddOrder_Peterfalvi_S16_NonExistenceG_TSideTypeP
import Definitions.hex_e3.hex_e9.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_HypothesisBasics
import Definitions.hex_e3.hex_d4.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_HypothesisSwap
import Definitions.hex_1c.hex_30.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_DegreesFirstSplit
import Definitions.hex_5f.hex_68.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_PairStructure
import Definitions.hex_50.hex_44.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_CountingLayer
import Definitions.hex_c5.hex_46.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_Canonicalization
import Definitions.hex_be.hex_0b.Def_OddOrder_Peterfalvi_S13_ElementaryAbelianKernel
import Definitions.hex_3f.hex_cb.Def_OddOrder_BG_Ch2_Uniqueness_S07_Theorem74
import Definitions.hex_99.hex_71.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_TSideDegrees
import Definitions.hex_70.hex_39.Def_OddOrder_Peterfalvi_S12_MaximalIII_IV_V_Core_Hypothesis
import Definitions.hex_ef.hex_c0.Def_OddOrder_Peterfalvi_S12_MaximalIII_IV_V_Core_CharacterParameters
import Definitions.hex_0d.hex_61.Def_OddOrder_Peterfalvi_S12_MaximalIII_IV_V_Core_DadeCalculations
import Definitions.hex_8a.hex_2f.Def_OddOrder_GroupTheory_RepresentationTheory_PrimeTIResidue
import Definitions.hex_2e.hex_f7.Def_OddOrder_GroupTheory_RepresentationTheory_InducedIrreducible
import Definitions.hex_f2.hex_d7.Def_OddOrder_GroupTheory_RepresentationTheory_ColumnOrthogonality
import Definitions.hex_32.hex_4a.Def_OddOrder_Peterfalvi_S13_Orthogonality
import Definitions.hex_2e.hex_7a.Def_OddOrder_Peterfalvi_S16_GridExpansion
import Definitions.hex_23.hex_65.Def_OddOrder_Peterfalvi_S15_CharacterDegreeEnginesSSide
import Definitions.hex_60.hex_7e.Def_OddOrder_Peterfalvi_S15_CharacterDegreeEngines
import Definitions.hex_68.hex_fe.Def_OddOrder_Peterfalvi_S15_CharacterDegreeSupply
import Definitions.hex_d4.hex_1f.Def_OddOrder_Peterfalvi_S16_NonExistenceG_CoherentProjectionRigidity
import Definitions.hex_8b.hex_4a.Def_OddOrder_Peterfalvi_S16_CoreLemmas
import Definitions.hex_8d.hex_c1.Def_OddOrder_Peterfalvi_S16_NonExistenceG_SubgroupM
import Definitions.hex_56.hex_85.Def_OddOrder_Peterfalvi_S16_NonExistenceG_BetaVanishing
import Definitions.hex_5b.hex_c7.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S14_TypePCounting_Basics
import Definitions.hex_4e.hex_94.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S14_TypePCounting_LocalStructure
import Definitions.hex_14.hex_db.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S14_TypePCounting_SigmaLengthOne
import Definitions.hex_ce.hex_92.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S14_TypePCounting_TypePDuality
import Definitions.hex_4a.hex_39.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S14_TypePCounting_GlobalCounting
import Definitions.hex_b4.hex_88.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S15_MF_SetupLemma151
import Definitions.hex_49.hex_1e.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S15_MF_Theorem152Helpers
import Definitions.hex_be.hex_fe.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S15_MF_Corollary155
import Definitions.hex_cb.hex_1a.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S15_MF_TIFailure
import Definitions.hex_ec.hex_8a.Def_OddOrder_BG_Ch4_FamilyOfMaximal_S15_MF_WitnessPGroup
import Definitions.hex_01.hex_a0.Def_OddOrder_GroupTheory_AInvariantComplement
import Definitions.hex_17.hex_2c.Def_OddOrder_Peterfalvi_S06_CertainTypeCharacters
import Definitions.hex_33.hex_a2.Def_OddOrder_Peterfalvi_S13_CoreStructure
import Definitions.hex_cc.hex_5e.Def_OddOrder_Peterfalvi_S13_Section16PairData
import Definitions.hex_e4.hex_22.Def_OddOrder_FeitThompsonSection16Core

namespace OddOrder

open OddOrder.BG

open OddOrder.GroupTheory

open OddOrder.Isaacs

open OddOrder.RepresentationTheory

open scoped Pointwise

universe u

theorem noMinimalSimpleOdd_of_section16 {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalSimpleOdd G)
    (hnoV : ¬ ∃ M : Subgroup G, M ∈ maximalSubgroups G ∧ IsTypeV M)
    (hncH0C : OddOrder.Peterfalvi.S13.H0CNoncoherenceRefuter G)
    (hyp : Peterfalvi.S16.Hypothesis (G := G)) :
    False := by sorry

end OddOrder
