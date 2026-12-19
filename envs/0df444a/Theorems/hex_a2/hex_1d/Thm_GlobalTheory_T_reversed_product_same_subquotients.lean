-- Prove2me | Theorems.hex_a2.hex_1d.Thm_GlobalTheory_T_reversed_product_same_subquotients
-- name    : GlobalTheory.T.reversed_product_same_subquotients
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:20:36.60477+00:00
-- url     : https://prove2.me/theorems/a21ddfa4-c879-5234-822b-3a37fcb333f9
-- title:
--   T: reversed product same subquotients
-- statement:
--   The T construction uses the reversed product same subquotients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReversedProductSameSubquotientsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReversedProductSameSubquotientsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReversedProductSameSubquotients
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_41.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientPreservesSubquotientAltBis
import Definitions.hex_57.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleContragredientOfInducedProductStatement
import Definitions.hex_a4.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReversedProductSameSubquotientsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reversed_product_same_subquotients : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k → ∀ {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) (hd' : ∑ a, (x (Fin.rev a)).1 = N) {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) k) W), IsSmooth σ → σ.IsIrreducible → IsSubquotient σ (prodIrr x hd) → IsSubquotient σ (prodIrr (fun a => x (Fin.rev a)) hd') := by sorry
