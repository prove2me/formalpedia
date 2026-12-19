-- Prove2me | Theorems.hex_5e.hex_c5.Thm_GlobalTheory_CompanionTheory_GenSwap_isSubquotient_prodIrr_swap
-- name    : GlobalTheory.CompanionTheory.GenSwap.isSubquotient_prodIrr_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:22:17.943373+00:00
-- url     : https://prove2.me/theorems/5ec54d2a-e308-5c37-87b0-c0f2c7d7f861
-- title:
--   Gen Swap: is Subquotient prod Irr swap
-- statement:
--   The Gen Swap construction uses the is Subquotient prod Irr swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSwapProductGeneric.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSwapProductGeneric.lean#L156-L164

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
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap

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

theorem GlobalTheory.CompanionTheory.GenSwap.isSubquotient_prodIrr_swap : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k → GlobalTheory.BZMir.Leib.WhitHeredity k → GlobalTheory.BZSeg.WhitRankIrr k → GlobalTheory.BZSeg.CuspGeneric k → ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ {h N : ℕ} (x : Fin h → IrrGL k), (∀ a, (x a).IsCusp) → ∀ (hd : ∑ a, (x a).1 = N) (j : ℕ) (hj : j + 1 < h) (hd' : ∑ a, (x (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ a)).1 = N) {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) k) W), IsSmooth σ → σ.IsIrreducible → IsGenericFor ψ σ → IsSubquotient σ (prodIrr x hd) → IsSubquotient σ (prodIrr (fun a => x (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ a)) hd') := by sorry
