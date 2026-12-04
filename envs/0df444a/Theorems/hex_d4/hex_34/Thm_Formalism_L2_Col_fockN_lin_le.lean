-- Prove2me | Theorems.hex_d4.hex_34.Thm_Formalism_L2_Col_fockN_lin_le
-- name    : Formalism.L2.Col.fockN_lin_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:34.71361+00:00
-- url     : https://prove2.me/theorems/d43468bf-726a-594b-9081-1745b21ac02c
-- title:
--   Col: fock N lin le
-- statement:
--   The Col construction uses the fock N lin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L39-L53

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

theorem Formalism.L2.Col.fockN_lin_le {β : Type} [Fintype β] (c : β → ℂ) (G : β → MvPolynomial σ ℂ) :
    fockN (∑ b, C (c b) * G b) ≤ (∑ b, ‖c b‖ ^ 2) * ∑ b, fockN (G b) := by sorry
