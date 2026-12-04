-- Prove2me | Theorems.hex_cc.hex_f5.Thm_Formalism_L2_Col_blkE_blockAct
-- name    : Formalism.L2.Col.blkE_blockAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:06.629871+00:00
-- url     : https://prove2.me/theorems/ccf54e8c-630e-5a67-ad87-e6b9c3718d00
-- title:
--   Col: blk E block Act
-- statement:
--   The Col construction uses the blk E block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L118-L128

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.blkE_blockAct (U : ι → Matrix (Fin n) (Fin n) ℂ) (τ : ι) (F : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    blkE τ (Formalism.GradedWeylDivisibility.blockAct ℂ U F) = Formalism.GradedWeylDivisibility.blockAct ℂ U (blkE τ F) := by sorry
