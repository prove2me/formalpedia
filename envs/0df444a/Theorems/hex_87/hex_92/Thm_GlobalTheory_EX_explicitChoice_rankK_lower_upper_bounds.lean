-- Prove2me | Theorems.hex_87.hex_92.Thm_GlobalTheory_EX_explicitChoice_rankK_lower_upper_bounds
-- name    : GlobalTheory.EX.explicitChoice_rankK_lower_upper_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:16.477033+00:00
-- url     : https://prove2.me/theorems/8792c7c1-f766-450e-bf0d-e527de6a8d42
-- title:
--   EX: explicit Choice rank K lower upper bounds
-- statement:
--   The EX construction uses the explicit Choice rank K lower upper bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRankKLowerUpperBounds.lean#L62-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRankKLowerUpperBounds.lean#L62-L106

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_08.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRankKLowerUpperBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.explicitChoice_rankK_lower_upper_bounds :
    SzRow (fun C D L => (C.P.CkLow * (D.R.m : ℝ) ^ jG * D.R.f * L.sc.L * L.sc.x ^ L.sc.eps ≤ D.R.k) ∧
      ((D.R.k : ℝ) ≤ L.sc.x ^ ((1 : ℝ) / 2) * D.R.n * R0 L) ∧ (Real.sqrt ((D.R.k : ℝ) / D.R.m) ≤ R0 L)) := by sorry
