-- Prove2me | Theorems.hex_b2.hex_8f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_sum_finrank_le
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.sum_finrank_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:23.820073+00:00
-- url     : https://prove2.me/theorems/b28f0871-0c74-44fe-9122-3d5752069f84
-- title:
--   Kernel Rank Algebraic: sum finrank le
-- statement:
--   The Kernel Rank Algebraic construction uses the sum finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L106-L120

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.sum_finrank_le {k W ι : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype ι] (K : ι → Submodule k W) (hK : iSupIndep K)
    (L : Submodule k W) (hL : ∀ i, K i ≤ L) :
    ∑ i, Module.finrank k (K i) ≤ Module.finrank k L := by sorry
