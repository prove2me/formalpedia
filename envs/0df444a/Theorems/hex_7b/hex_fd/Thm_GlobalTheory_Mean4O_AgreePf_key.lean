-- Prove2me | Theorems.hex_7b.hex_fd.Thm_GlobalTheory_Mean4O_AgreePf_key
-- name    : GlobalTheory.Mean4O.AgreePf.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:43.580035+00:00
-- url     : https://prove2.me/theorems/7bfd9aed-070b-564e-a641-e6848802233c
-- title:
--   Agree Pf: key
-- statement:
--   The Agree Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AgreementOfPolynomialFamilies.lean#L126-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AgreementOfPolynomialFamilies.lean#L126-L228

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.AgreePf

theorem GlobalTheory.Mean4O.AgreePf.key {e : ℕ} (M : Man e) {ι : Type} [Fintype ι] {N : ℕ} (F : An M ι N) (j : ℕ) (hR : F.FamR j)
    (hS : F.FamS) (Λ : ℝ) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C : ℝ, ∀ (K : Calc M) (v : K.V) (u : ι → Fin N → ℝ) (s : ℝ),
      Dom u → ‖u‖ ≤ Λ → 0 < s → s ≤ s₀ →
      (∀ g, M.Smooth g → ∀ σ, LeviEq (M.A σ) (K.c1 (v + K.ar g) σ) (F.form u s g σ)) →
      M.Smooth (F.phS u s) ∧ ∀ R : ℝ, Real.exp 2 ≤ R → ((s ^ 2)⁻¹) ^ 2 ≤ R →
        |K.top (v + K.ar (F.phS u s)) - K.top (v + K.ar (F.phR R u))| ≤ C * s := by sorry
