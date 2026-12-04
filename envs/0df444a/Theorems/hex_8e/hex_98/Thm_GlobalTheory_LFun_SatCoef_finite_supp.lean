-- Prove2me | Theorems.hex_8e.hex_98.Thm_GlobalTheory_LFun_SatCoef_finite_supp
-- name    : GlobalTheory.LFun.SatCoef.finite_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:34:25.511782+00:00
-- url     : https://prove2.me/theorems/8e9896f5-8a17-5f0a-b5cc-0cc9b503d800
-- title:
--   Sat Coef: finite supp
-- statement:
--   The Sat Coef construction uses the finite supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitarySatakeTransformIsLaurentPolynomial.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitarySatakeTransformIsLaurentPolynomial.lean#L31-L33

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomial
import Theorems.hex_f7.hex_3b.Thm_Formalism_UG_P_finite_supp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SatCoef
open GlobalTheory.InertThetaCompare
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}

theorem GlobalTheory.LFun.SatCoef.finite_supp (hU : IsUnramInv ϖ σ q) {h : GU σ n → ℂ} (hh : h ∈ Hecke ℂ (KU σ n)) :
    {x : GU σ n ⧸ KU σ n | h x.out ≠ 0}.Finite := by sorry
