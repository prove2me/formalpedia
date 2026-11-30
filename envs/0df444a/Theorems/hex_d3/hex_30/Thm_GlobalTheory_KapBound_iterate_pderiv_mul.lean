-- Prove2me | Theorems.hex_d3.hex_30.Thm_GlobalTheory_KapBound_iterate_pderiv_mul
-- name    : GlobalTheory.KapBound.iterate_pderiv_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:09.484368+00:00
-- url     : https://prove2.me/theorems/d330a163-8c5c-463f-ac2d-9ca614b24d89
-- title:
--   Kap Bound: iterate pderiv mul
-- statement:
--   The Kap Bound construction uses the iterate pderiv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaHookBound.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaHookBound.lean#L13-L27

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchurStatement
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
import Definitions.hex_d8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBoundStatement
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
import Definitions.hex_23.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.KapBound

theorem GlobalTheory.KapBound.iterate_pderiv_mul {σ : Type} (i : σ) (n : ℕ) (P Q : MvPolynomial σ ℝ) :
    (pderiv i)^[n] (P * Q) = ∑ ij ∈ antidiagonal n,
      (n.choose ij.1 : MvPolynomial σ ℝ) * ((pderiv i)^[ij.1] P * (pderiv i)^[ij.2] Q) := by sorry
