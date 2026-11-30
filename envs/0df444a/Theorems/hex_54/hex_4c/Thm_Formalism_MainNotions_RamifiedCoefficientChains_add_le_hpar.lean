-- Prove2me | Theorems.hex_54.hex_4c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_add_le_hpar
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.add_le_hpar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:36:24.064072+00:00
-- url     : https://prove2.me/theorems/544c8798-287f-5a39-9353-5f4ba48d1b4c
-- title:
--   Ramified Coefficient Chains: add le hpar
-- statement:
--   The Ramified Coefficient Chains construction uses the add le hpar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L149-L151

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.RamifiedCoefficientChains.add_le_hpar (n : ℕ) [NeZero n] (b : ZMod n → ℕ) (S : ℕ) (i : ZMod n) :
    b i + S ≤ hpar n b S := by sorry
