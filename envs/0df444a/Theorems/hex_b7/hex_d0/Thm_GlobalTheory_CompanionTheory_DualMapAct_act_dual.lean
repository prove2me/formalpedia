-- Prove2me | Theorems.hex_b7.hex_d0.Thm_GlobalTheory_CompanionTheory_DualMapAct_act_dual
-- name    : GlobalTheory.CompanionTheory.DualMapAct.act_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:22:47.079952+00:00
-- url     : https://prove2.me/theorems/b7d0cb57-ce80-55c2-b2d6-1eddb3ce0dbf
-- title:
--   Dual Map Act: act dual
-- statement:
--   The Dual Map Act construction uses the act dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugateInverseRightAction.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugateInverseRightAction.lean#L10-L15

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_57.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugateInverseRightAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualMapAct

theorem GlobalTheory.CompanionTheory.DualMapAct.act_dual : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}, ∀ (o : Op E a) (φ : Sm E a)
    (h1 : (fun g => star (φ.1 (invA E a g))) ∈ Sm E a)
    (h2 : (fun g => star ((act (invTOp o) φ).1 (invA E a g))) ∈ Sm E a),
    act o (⟨fun g => star (φ.1 (invA E a g)), h1⟩ : Sm E a) =
      ⟨fun g => star ((act (invTOp o) φ).1 (invA E a g)), h2⟩ := by sorry
