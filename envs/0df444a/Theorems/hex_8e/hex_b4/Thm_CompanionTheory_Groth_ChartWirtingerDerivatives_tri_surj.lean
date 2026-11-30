-- Prove2me | Theorems.hex_8e.hex_b4.Thm_CompanionTheory_Groth_ChartWirtingerDerivatives_tri_surj
-- name    : CompanionTheory.Groth.ChartWirtingerDerivatives.tri_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:36:21.840151+00:00
-- url     : https://prove2.me/theorems/8eb46118-29ed-5446-860a-efc84066d5cb
-- title:
--   Chart Wirtinger Derivatives: tri surj
-- statement:
--   The Chart Wirtinger Derivatives construction uses the tri surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/TriSupportedLe.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/TriSupportedLe.lean#L46-L56

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.ChartWirtingerDerivatives

theorem CompanionTheory.Groth.ChartWirtingerDerivatives.tri_surj {σ : Type*} (w : σ → ℕ) (ψ : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ)
    (h : ∀ s, ∃ (ε : ℤˣ) (p : MvPolynomial σ ℤ), (∀ t ∈ p.vars, w t < w s) ∧
      ψ (X s) = (ε : ℤ) • X s + p) : Function.Surjective ψ := by sorry
