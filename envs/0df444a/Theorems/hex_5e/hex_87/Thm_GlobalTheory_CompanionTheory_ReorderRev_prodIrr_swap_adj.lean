-- Prove2me | Theorems.hex_5e.hex_87.Thm_GlobalTheory_CompanionTheory_ReorderRev_prodIrr_swap_adj
-- name    : GlobalTheory.CompanionTheory.ReorderRev.prodIrr_swap_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:44:48.860499+00:00
-- url     : https://prove2.me/theorems/5e870250-01b8-5e7e-a581-de1286e1229b
-- title:
--   Reorder Rev: prod Irr swap adj
-- statement:
--   The Reorder Rev construction uses the prod Irr swap adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L169-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L169-L198

import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReorderRev
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 400000

theorem GlobalTheory.CompanionTheory.ReorderRev.prodIrr_swap_adj {h N : ℕ} (y : Fin h → IrrGL k) (i j : Fin h) (hij : (j : ℕ) = i + 1)
    (C : ∀ (q : ℕ) (hq : ∑ t, (![y i, y j] t).1 = q) (hq' : ∑ t, (![y j, y i] t).1 = q),
      Nonempty ((prodIrr ![y i, y j] hq).Equiv (prodIrr ![y j, y i] hq')))
    (hd : ∑ a, (y a).1 = N) (hd' : ∑ a, ((y ∘ Equiv.swap i j) a).1 = N) :
    Nonempty ((prodIrr y hd).Equiv (prodIrr (y ∘ Equiv.swap i j) hd')) := by sorry
