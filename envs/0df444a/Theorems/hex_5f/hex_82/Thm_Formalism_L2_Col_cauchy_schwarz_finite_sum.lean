-- Prove2me | Theorems.hex_5f.hex_82.Thm_Formalism_L2_Col_cauchy_schwarz_finite_sum
-- name    : Formalism.L2.Col.cauchy_schwarz_finite_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:51:59.341703+00:00
-- url     : https://prove2.me/theorems/5f82dfbd-d813-5165-820d-9b04dfda3370
-- title:
--   Col: cauchy schwarz finite sum
-- statement:
--   The Col construction uses the cauchy schwarz finite sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L33-L37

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
variable {σ : Type}

theorem Formalism.L2.Col.cauchy_schwarz_finite_sum {β : Type} [Fintype β] (c z : β → ℂ) : ‖∑ b, c b * z b‖ ^ 2 ≤ (∑ b, ‖c b‖ ^ 2) * ∑ b, ‖z b‖ ^ 2 := by sorry
