-- Prove2me | Theorems.hex_56.hex_c4.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mapsTo_G
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.mapsTo_G
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:35:36.454509+00:00
-- url     : https://prove2.me/theorems/56c4cbcc-a68a-5923-ae12-89645dceffe5
-- title:
--   Kernel Rank Algebraic: maps To G
-- statement:
--   The Kernel Rank Algebraic construction uses the maps To G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L35-L44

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.mapsTo_G {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] (t π : A) (α : k) :
    ∀ v ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k M t) α,
      (Algebra.lsmul k k M π : Module.End k M) v ∈
        Module.End.maxGenEigenspace (Algebra.lsmul k k M t) α := by sorry
