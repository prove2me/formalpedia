-- Prove2me | Theorems.hex_a6.hex_8c.Thm_QH_sum_cN_le
-- name    : QH.sum_cN_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:51:25.452852+00:00
-- url     : https://prove2.me/theorems/a68ce725-ff7b-41f5-ab65-f2ca66f5af22
-- title:
--   QH: sum c N le
-- statement:
--   The QH construction uses the sum c N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/SumCNLe.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/SumCNLe.lean#L8-L27

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_df.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_TailMertens
import Definitions.hex_bf.hex_03.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SumCNLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open QH

theorem QH.sum_cN_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y Z : ℝ, 0 ≤ y → 2 ≤ Z → ∑ n ∈ Icc 1 ⌊Z⌋₊, cN y n ≤ C * y * Real.log Z := by sorry
