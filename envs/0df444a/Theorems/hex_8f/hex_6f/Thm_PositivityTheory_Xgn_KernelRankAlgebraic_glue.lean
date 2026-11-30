-- Prove2me | Theorems.hex_8f.hex_6f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_glue
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.glue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:12.951983+00:00
-- url     : https://prove2.me/theorems/8f6f6b84-aa6c-536c-815c-3fa9c84690db
-- title:
--   Kernel Rank Algebraic: glue
-- statement:
--   The Kernel Rank Algebraic construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L221-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L221-L268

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.glue {A W : Type} [CommRing A] [IsArtinianRing A] [AddCommGroup W] [Module A W]
    [Module.Finite A W] (r : ℕ)
    (h : ∀ m : Ideal A, m.IsMaximal → ∃ x : Fin r → W, (⊤ : Submodule A W) ≤
      Submodule.span A (Set.range x) ⊔ m • (⊤ : Submodule A W)) :
    ∃ x : Fin r → W, Submodule.span A (Set.range x) = ⊤ := by sorry
