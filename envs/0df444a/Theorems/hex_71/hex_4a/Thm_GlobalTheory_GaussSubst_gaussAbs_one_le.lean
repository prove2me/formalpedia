-- Prove2me | Theorems.hex_71.hex_4a.Thm_GlobalTheory_GaussSubst_gaussAbs_one_le
-- name    : GlobalTheory.GaussSubst.gaussAbs_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:52:47.610406+00:00
-- url     : https://prove2.me/theorems/714afb62-7c13-521e-b421-048a6514bc1d
-- title:
--   Gauss Subst: gauss Abs one le
-- statement:
--   The Gauss Subst construction uses the gauss Abs one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L29-L33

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

theorem GlobalTheory.GaussSubst.gaussAbs_one_le {τ : Type} : ReciprocityTheory.MultiplicativeHeights.gaussAbs v (1 : MvPolynomial τ E) ≤ 1 := by sorry
