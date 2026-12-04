-- Prove2me | Theorems.hex_d7.hex_a3.Thm_Formalism_L2_Col_neg_log_monomial_constant
-- name    : Formalism.L2.Col.neg_log_monomial_constant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:59:35.145661+00:00
-- url     : https://prove2.me/theorems/d7a3baf1-088a-5e5c-a9ca-1d32c678a10f
-- title:
--   Col: neg log monomial constant
-- statement:
--   The Col construction uses the neg log monomial constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MultiFactorialEqTripleProd.lean#L158-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MultiFactorialEqTripleProd.lean#L158-L169

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.neg_log_monomial_constant {κ : ℕ} (lam : ι → DomWeight (κ + 1)) :
    -Real.log (monC lam) = ∑ τ, ((dW (lam τ) : ℝ) * Real.log ((κ : ℝ) + 1)
      + ((κ : ℝ) + 1) * (κ : ℝ) / 2 * Real.log (((lam τ).natW 0 : ℝ) + κ + 1)) := by sorry
