-- Prove2me | Theorems.hex_b2.hex_ea.Thm_GlobalTheory_GLq_Leibniz_wh_hcL_of_deg
-- name    : GlobalTheory.GLq.Leibniz.wh_hcL_of_deg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:25:12.304288+00:00
-- url     : https://prove2.me/theorems/b2eaa81c-a392-5167-8608-19558970373b
-- title:
--   Leibniz: wh hc L of deg
-- statement:
--   The Leibniz construction uses the wh hc L of deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BernsteinZelevinskyDerivativeHarishChandraProduct.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BernsteinZelevinskyDerivativeHarishChandraProduct.lean#L97-L100

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_ce.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Leibniz
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.Leibniz.wh_hcL_of_deg (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (L : List (Pc g)) (n : ℕ) (hn : degL L = n)
    (hL : ∀ p ∈ L, IsCusp p.2 ∧ wh ψ p.2 = 1) : wh ψ (hcL L n) = 1 := by sorry
