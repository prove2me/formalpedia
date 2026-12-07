-- Prove2me | Theorems.hex_a7.hex_5f.Thm_GlobalTheory_GaussSubst_gaussAbs_aeval_le
-- name    : GlobalTheory.GaussSubst.gaussAbs_aeval_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:52:51.750624+00:00
-- url     : https://prove2.me/theorems/a75f4b70-b8e5-5c3d-9426-0e681447cabd
-- title:
--   Gauss Subst: gauss Abs aeval le
-- statement:
--   The Gauss Subst construction uses the gauss Abs aeval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L63-L77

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

theorem GlobalTheory.GaussSubst.gaussAbs_aeval_le : ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E) (σ τ : Type)
    (φ : σ → MvPolynomial τ E) (g : MvPolynomial σ E),
    (∀ i, ReciprocityTheory.MultiplicativeHeights.gaussAbs v (φ i) ≤ 1) →
      ReciprocityTheory.MultiplicativeHeights.gaussAbs v (aeval φ g) ≤ ReciprocityTheory.MultiplicativeHeights.gaussAbs v g := by sorry
