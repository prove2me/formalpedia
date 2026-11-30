-- Prove2me | Theorems.hex_79.hex_80.Thm_Formalism_MainNotions_RamifiedCoefficientChains_floor_a_le
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.floor_a_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:56.272206+00:00
-- url     : https://prove2.me/theorems/7980881e-ee04-59b2-86d3-d2a9f3d920c2
-- title:
--   Ramified Coefficient Chains: floor a le
-- statement:
--   The Ramified Coefficient Chains construction uses the floor a le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L143-L147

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.floor_a_le (l H η bi : ℕ) (hl : 2 ≤ l) (h : 2 * aR l H + (η : ℝ) + 1 ≤ (bi : ℝ)) :
    2 * ⌊aR l H⌋₊ + η + 1 ≤ bi := by sorry
