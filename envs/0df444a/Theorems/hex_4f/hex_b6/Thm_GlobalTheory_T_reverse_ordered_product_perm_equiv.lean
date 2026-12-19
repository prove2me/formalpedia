-- Prove2me | Theorems.hex_4f.hex_b6.Thm_GlobalTheory_T_reverse_ordered_product_perm_equiv
-- name    : GlobalTheory.T.reverse_ordered_product_perm_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:19:50.667484+00:00
-- url     : https://prove2.me/theorems/4fb6f20c-afc1-54c9-8ae4-f482c3df673e
-- title:
--   T: reverse ordered product perm equiv
-- statement:
--   The T construction uses the reverse ordered product perm equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquivStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquivStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_30.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquivStatement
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

theorem GlobalTheory.T.reverse_ordered_product_perm_equiv : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → LUnlinkedComm k → ∀ {h N : ℕ} (Γ : Fin h → Segment k) (σ : Equiv.Perm (Fin h)) (y : Fin h → IrrGL k) (hd : ∑ a, (y a).1 = N) (hd' : ∑ a, (y (σ a)).1 = N), IsRevOrdered Γ → IsRevOrdered (Γ ∘ σ) → (∀ i, IsLSeg (Γ i) (y i).rep) → Nonempty ((prodIrr y hd).Equiv (prodIrr (y ∘ σ) hd')) := by sorry
