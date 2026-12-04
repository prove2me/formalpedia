-- Prove2me | Theorems.hex_52.hex_97.Thm_Formalism_L2_Col_brp_finsum_comb
-- name    : Formalism.L2.Col.brp_finsum_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:52:01.323843+00:00
-- url     : https://prove2.me/theorems/5297e6a0-4975-5db5-b56c-78f57a00aa3f
-- title:
--   Col: brp finsum comb
-- statement:
--   The Col construction uses the brp finsum comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L140-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L140-L157

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory

theorem Formalism.L2.Col.brp_finsum_comb {α : Type} (c : α → ℝ) (x0 x1 x2 : α → ℤ) (k : ℤ) (m : ℕ)
    (h0 : (Function.support x0).Finite) (h2 : (Function.support x2).Finite)
    (h : ∀ p, (m : ℤ) * x1 p = m * x0 p + k * x2 p) :
    (m : ℝ) * ∑ᶠ p, c p * (x1 p : ℝ) = (m : ℝ) * ∑ᶠ p, c p * (x0 p : ℝ) + (k : ℝ) * ∑ᶠ p, c p * (x2 p : ℝ) := by sorry
