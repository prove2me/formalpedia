-- Prove2me | Theorems.hex_a7.hex_64.Thm_GlobalTheory_T_tensor_product_rank_le_one
-- name    : GlobalTheory.T.tensor_product_rank_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:20.053993+00:00
-- url     : https://prove2.me/theorems/a764897d-dcd7-5f76-a228-899c1600e2bd
-- title:
--   T: tensor product rank le one
-- statement:
--   The T construction uses the tensor product rank le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorProductRankLeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorProductRankLeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_86.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductRankLeOne
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductRankLeOneStatement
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

theorem GlobalTheory.T.tensor_product_rank_le_one : ∀ {α : Type} [Fintype α] (M : α → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)], (∀ a, Module.rank ℂ (M a) ≤ 1) → Module.rank ℂ (⨂[ℂ] a, M a) ≤ 1 := by sorry
