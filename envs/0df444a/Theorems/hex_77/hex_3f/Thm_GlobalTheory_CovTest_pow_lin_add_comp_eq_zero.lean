-- Prove2me | Theorems.hex_77.hex_3f.Thm_GlobalTheory_CovTest_pow_lin_add_comp_eq_zero
-- name    : GlobalTheory.CovTest.pow_lin_add_comp_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:45.400256+00:00
-- url     : https://prove2.me/theorems/773fa668-0a20-5608-abb0-f23981dc3fcc
-- title:
--   Cov Test: pow lin add comp eq zero
-- statement:
--   The Cov Test construction uses the pow lin add comp eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowLinAddCompEqZero.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowLinAddCompEqZero.lean#L31-L43

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_85.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymOfEventually
import Definitions.hex_f1.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowLinAddCompEqZero
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CovTest

theorem GlobalTheory.CovTest.pow_lin_add_comp_eq_zero {ι : Type} [Fintype ι] (d : ℕ) (Φ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (e : ι → ι)
    (h : ∀ n : ι → ℤ, Φ (GlobalTheory.ArInt.lin (fun i => (n i : ℝ)) ^ d) + Φ (GlobalTheory.ArInt.lin (fun i => (n (e i) : ℝ)) ^ d) = 0)
    (x : ι → ℝ) : Φ (GlobalTheory.ArInt.lin x ^ d) + Φ (GlobalTheory.ArInt.lin (fun i => x (e i)) ^ d) = 0 := by sorry
