-- Prove2me | Theorems.hex_a1.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pchain_of_gen
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.pchain_of_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:04.347596+00:00
-- url     : https://prove2.me/theorems/a14cac03-a777-46c9-a7f5-a567b887c415
-- title:
--   Local Length Bound: pchain of gen
-- statement:
--   The Local Length Bound construction uses the pchain of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L224-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L224-L230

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

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.pchain_of_gen {lenO : ℕ∞} {m : ℕ} {c : ℝ} {A B : Submodule O FF}
    (h : PStep lenO m c A B True) : PChain lenO m c A B 1 0 := by sorry
