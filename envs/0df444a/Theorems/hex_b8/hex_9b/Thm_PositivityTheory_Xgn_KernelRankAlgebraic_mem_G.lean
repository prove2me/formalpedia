-- Prove2me | Theorems.hex_b8.hex_9b.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mem_G
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.mem_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:37:45.160191+00:00
-- url     : https://prove2.me/theorems/b89b2577-5328-4679-9b91-bc98299f5783
-- title:
--   Kernel Rank Algebraic: mem G
-- statement:
--   The Kernel Rank Algebraic construction uses the mem G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L25-L33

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.mem_G {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] (t : A) (α : k) (v : M) :
    v ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k M t) α ↔
      ∃ n : ℕ, (t - algebraMap k A α) ^ n • v = 0 := by sorry
