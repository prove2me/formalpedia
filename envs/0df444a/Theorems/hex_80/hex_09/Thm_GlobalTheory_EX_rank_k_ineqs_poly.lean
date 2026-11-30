-- Prove2me | Theorems.hex_80.hex_09.Thm_GlobalTheory_EX_rank_k_ineqs_poly
-- name    : GlobalTheory.EX.rank_k_ineqs_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:27:51.980827+00:00
-- url     : https://prove2.me/theorems/8009fb31-64e5-5170-80dc-caa3846210c2
-- title:
--   EX: rank k ineqs poly
-- statement:
--   The EX construction uses the rank k ineqs poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRankKLowerUpperBounds.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRankKLowerUpperBounds.lean#L50-L60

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

theorem GlobalTheory.EX.rank_k_ineqs_poly (C w y n m k : ℝ) (hw : 0 < w) (hy : 128 * |C| + 2 ≤ y)
    (hn1 : w ^ 4 * y ^ 128 ≤ n) (hn2 : n ≤ 2 * (w ^ 4 * y ^ 128))
    (hm1 : w / y ≤ m) (hm2 : m ≤ 2 * (w / y))
    (hk1 : w ^ 9 * y ^ 160 ≤ k) (hk2 : k ≤ 2 * (w ^ 9 * y ^ 160)) :
    C * m ^ 5 * (2 * n) * y ^ 16 * y ^ 16 ≤ k ∧ k ≤ w * n * (n * (y ^ 16)⁻¹) ∧
      Real.sqrt (k / m) ≤ n * (y ^ 16)⁻¹ := by sorry
