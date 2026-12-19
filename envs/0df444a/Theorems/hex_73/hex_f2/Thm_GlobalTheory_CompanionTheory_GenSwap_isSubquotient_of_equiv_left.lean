-- Prove2me | Theorems.hex_73.hex_f2.Thm_GlobalTheory_CompanionTheory_GenSwap_isSubquotient_of_equiv_left
-- name    : GlobalTheory.CompanionTheory.GenSwap.isSubquotient_of_equiv_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:25:25.640245+00:00
-- url     : https://prove2.me/theorems/73f24d51-f302-5c46-afe7-5239467ff630
-- title:
--   Gen Swap: is Subquotient of equiv left
-- statement:
--   The Gen Swap construction uses the is Subquotient of equiv left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSwapProductGeneric.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSwapProductGeneric.lean#L30-L33

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_86.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOneStatement
import Definitions.hex_a4.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReversedProductSameSubquotientsStatement
import Definitions.hex_4a.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericHasGenericIrreducibleSubquotientStatement
import Definitions.hex_6c.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductOfProductsAssociative
import Definitions.hex_75.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductPreservesSubquotientStatement
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
import Definitions.hex_e0.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapProductSegments
import Definitions.hex_2c.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProduct
import Definitions.hex_e4.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjective
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_4c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSwapProductGeneric
import Theorems.hex_c2.hex_40.Thm_GlobalTheory_CompanionTheory_GenRev_isSubquotient_of_equiv_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenSwap
open GlobalTheory.CompanionTheory.BZSwap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.GenSwap.isSubquotient_of_equiv_left {G V W U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup U] [Module ℂ U] {σ : Representation ℂ G W} {τ : Representation ℂ G U}
    {ρ : Representation ℂ G V} (E : σ.Equiv τ) (h : IsSubquotient σ ρ) : IsSubquotient τ ρ := by sorry
