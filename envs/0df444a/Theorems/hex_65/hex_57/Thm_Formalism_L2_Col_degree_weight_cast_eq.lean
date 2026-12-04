-- Prove2me | Theorems.hex_65.hex_57.Thm_Formalism_L2_Col_degree_weight_cast_eq
-- name    : Formalism.L2.Col.degree_weight_cast_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:57:40.552379+00:00
-- url     : https://prove2.me/theorems/65574675-da8c-5f78-a6f2-3f1d11d3ef6f
-- title:
--   Col: degree weight cast eq
-- statement:
--   The Col construction uses the degree weight cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MultiFactorialEqTripleProd.lean#L179-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MultiFactorialEqTripleProd.lean#L179-L184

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
open Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {ι : Type} [Fintype ι]

theorem Formalism.L2.Col.degree_weight_cast_eq {n κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : (dW lam : ℝ) = (wt (plus (castW h lam)) : ℝ) := by sorry
