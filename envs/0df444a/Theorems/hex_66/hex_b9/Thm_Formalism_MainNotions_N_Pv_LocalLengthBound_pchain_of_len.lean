-- Prove2me | Theorems.hex_66.hex_b9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pchain_of_len
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.pchain_of_len
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:12.806586+00:00
-- url     : https://prove2.me/theorems/66b96269-2af4-5fc2-90a7-24bed33c743a
-- title:
--   Local Length Bound: pchain of len
-- statement:
--   The Local Length Bound construction uses the pchain of len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L232-L238

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.pchain_of_len {lenO : ℕ∞} {m : ℕ} {c : ℝ} {A B : Submodule O FF}
    (h : PStep lenO m c A B False) : PChain lenO m c A B 0 1 := by sorry
