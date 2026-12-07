-- Prove2me | Theorems.hex_4b.hex_bb.Thm_GlobalTheory_GaussSubst_gaussAbs_pow_le_one
-- name    : GlobalTheory.GaussSubst.gaussAbs_pow_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:52:34.853011+00:00
-- url     : https://prove2.me/theorems/4bbb8cf2-bb73-5c42-836b-4abb231f8837
-- title:
--   Gauss Subst: gauss Abs pow le one
-- statement:
--   The Gauss Subst construction uses the gauss Abs pow le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L35-L42

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial
open GlobalTheory GlobalTheory.GaussSubst
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

theorem GlobalTheory.GaussSubst.gaussAbs_pow_le_one {τ : Type} (f : MvPolynomial τ E)
    (hf : ReciprocityTheory.MultiplicativeHeights.gaussAbs v f ≤ 1) (n : ℕ) : ReciprocityTheory.MultiplicativeHeights.gaussAbs v (f ^ n) ≤ 1 := by sorry
