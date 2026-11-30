-- Prove2me | Theorems.hex_90.hex_1b.Thm_GlobalTheory_T_product_single_nonzero_factor_equiv
-- name    : GlobalTheory.T.product_single_nonzero_factor_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:17:40.69046+00:00
-- url     : https://prove2.me/theorems/901b07c4-8bbc-52ab-b04e-a931ba67887a
-- title:
--   T: product single nonzero factor equiv
-- statement:
--   The T construction uses the product single nonzero factor equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSingleNonzeroFactorEquivStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSingleNonzeroFactorEquivStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ea.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSingleNonzeroFactorEquiv
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_96.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactorsStatement
import Definitions.hex_ef.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSingleNonzeroFactorEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.product_single_nonzero_factor_equiv : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {h N : ℕ} (Y : Fin h → IrrGL k) (hd : ∑ a, (Y a).1 = N) (i₀ : Fin h), (∀ i, i ≠ i₀ → (Y i).1 = 0) → ∃ z : IrrCl (GL (Fin N) k), (⟨N, z⟩ : IrrGL k) = Y i₀ ∧ Nonempty ((prodIrr Y hd).Equiv z.rep.ρ) := by sorry
