-- Prove2me | Theorems.hex_6c.hex_25.Thm_GlobalTheory_Mean4O_CalcModel_calcWith_top
-- name    : GlobalTheory.Mean4O.CalcModel.calcWith_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:41:48.370793+00:00
-- url     : https://prove2.me/theorems/6c25ff5f-fc82-534f-a481-cdfb2f8e253d
-- title:
--   Calc Model: calc With top
-- statement:
--   The Calc Model construction uses the calc With top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L164-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L164-L176

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel
open InhabCalc
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] (P : ι → M.Pot) (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))

theorem GlobalTheory.Mean4O.CalcModel.calcWith_top (Φ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (a : ι → ℝ) :
    (calcWith P hP Φ).top (∑ i, a i • (show (calcWith P hP Φ).V from cls M P hP i)) = Φ (lin a ^ (e + 1)) := by sorry
