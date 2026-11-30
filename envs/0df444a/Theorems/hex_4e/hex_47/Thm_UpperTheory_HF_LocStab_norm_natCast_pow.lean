-- Prove2me | Theorems.hex_4e.hex_47.Thm_UpperTheory_HF_LocStab_norm_natCast_pow
-- name    : UpperTheory.HF.LocStab.norm_natCast_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:54.25843+00:00
-- url     : https://prove2.me/theorems/4e47ec21-2767-4f90-88c2-ca3cbfd5080b
-- title:
--   Loc Stab: norm nat Cast pow
-- statement:
--   The Loc Stab construction uses the norm nat Cast pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L148-L153

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.HF.LocStab.norm_natCast_pow (c : E →+* PadicAlgCl l) (m : ℕ) :
    ‖c ((l : E) ^ m)‖ = ((l : ℝ)⁻¹) ^ m := by sorry
