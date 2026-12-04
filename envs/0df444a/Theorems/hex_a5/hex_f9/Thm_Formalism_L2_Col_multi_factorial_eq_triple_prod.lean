-- Prove2me | Theorems.hex_a5.hex_f9.Thm_Formalism_L2_Col_multi_factorial_eq_triple_prod
-- name    : Formalism.L2.Col.multi_factorial_eq_triple_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:59:15.944191+00:00
-- url     : https://prove2.me/theorems/a5f9f1e1-2563-5df0-9199-9ad3057f360e
-- title:
--   Col: multi factorial eq triple prod
-- statement:
--   The Col construction uses the multi factorial eq triple prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MultiFactorialEqTripleProd.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MultiFactorialEqTripleProd.lean#L114-L120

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

theorem Formalism.L2.Col.multi_factorial_eq_triple_prod (m : (ι × Fin n × Fin n) →₀ ℕ) : mfact m = ∏ τ : ι, ∏ s : Fin n, ∏ a : Fin n, (m (τ, a, s)).factorial := by sorry
