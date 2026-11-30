-- Prove2me | Theorems.hex_89.hex_27.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_finrank_le_of_nil
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.finrank_le_of_nil
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:39.760417+00:00
-- url     : https://prove2.me/theorems/8927812b-56fe-4bd4-b54d-68a6fbe5d893
-- title:
--   Kernel Rank Algebraic: finrank le of nil
-- statement:
--   The Kernel Rank Algebraic construction uses the finrank le of nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L46-L54

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic

theorem PositivityTheory.Xgn.KernelRankAlgebraic.finrank_le_of_nil {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (π : Module.End k W) (e : ℕ) (hπ : π ^ e = 0) :
    Module.finrank k W ≤ Module.finrank k (LinearMap.ker π) * e := by sorry
