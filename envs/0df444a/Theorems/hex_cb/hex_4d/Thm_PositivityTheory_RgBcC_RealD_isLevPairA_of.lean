-- Prove2me | Theorems.hex_cb.hex_4d.Thm_PositivityTheory_RgBcC_RealD_isLevPairA_of
-- name    : PositivityTheory.RgBcC.RealD.isLevPairA_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:06:51.690484+00:00
-- url     : https://prove2.me/theorems/cb4d5f1a-98b1-5bec-abc8-d4d9b87e0d71
-- title:
--   Real D: is Lev Pair A of
-- statement:
--   The Real D construction uses the is Lev Pair A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/InjectiveDecompositionAction.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/InjectiveDecompositionAction.lean#L57-L59

import Definitions.hex_e1.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsLevPairA
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
variable {n : ℕ}

theorem PositivityTheory.RgBcC.RealD.isLevPairA_of {V : Type} [AddCommGroup V] [Module ℂ V] {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (h : IsPairA E1 E2) (lev : Fin n → ℕ) : IsLevPairA lev E1 E2 := by sorry
