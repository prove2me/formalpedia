-- Prove2me | Theorems.hex_75.hex_78.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_pow_finrank_kill
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.pow_finrank_kill
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:50.573269+00:00
-- url     : https://prove2.me/theorems/75783183-de57-4aef-9652-b3fe25bf29cf
-- title:
--   Kernel Rank Algebraic: pow finrank kill
-- statement:
--   The Kernel Rank Algebraic construction uses the pow finrank kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L56-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L56-L93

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.pow_finrank_kill {k A : Type} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
    (t π : A) (α : k) (hα : α ≠ 0) (hnil : IsNilpotent (π * t)) :
    ∀ v ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k A t) α,
      π ^ (Module.finrank k (Module.End.maxGenEigenspace (Algebra.lsmul k k A t) α)) * v = 0 := by sorry
