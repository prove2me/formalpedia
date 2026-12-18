-- Prove2me | Theorems.hex_68.hex_5d.Thm_GlobalTheory_ArDegIndep_MixLimit_int_tendsto_zero
-- name    : GlobalTheory.ArDegIndep.MixLimit.int_tendsto_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:05:55.73178+00:00
-- url     : https://prove2.me/theorems/685d8e93-38f4-52ba-b769-1091328a4cba
-- title:
--   Mix Limit: int tendsto zero
-- statement:
--   The Mix Limit construction uses the int tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralDifferenceZero.lean#L24-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralDifferenceZero.lean#L24-L87

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncationStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowthStatement
import Definitions.hex_cf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimitStatement
import Definitions.hex_41.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocallyStatement
import Definitions.hex_80.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZero
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.MixLimit

theorem GlobalTheory.ArDegIndep.MixLimit.int_tendsto_zero {e : ℕ} (M : Man e) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ σ, ∃ C : ℝ, Tail (M.A σ) (M.Z σ) (M.r σ) (M.Om σ) K C)
    (P : ℝ → Fin e → M.Pot) (g : ℝ → M.Fun) (a : ℝ) (ha : 0 ≤ a)
    (hP : ∀ᶠ R in atTop, ∀ i σ, Comb (M.A σ) (M.Z σ) (M.r σ) (M.Om σ) K (P R i σ))
    (hg : ∀ᶠ R in atTop, ∀ σ, Continuous (g R σ))
    (hlog : ∀ᶠ R in atTop, ∀ σ x, x ∉ M.Z σ → |g R σ x| ≤ a * Real.log (M.r σ x))
    (hsmall : ∀ ℓ δ : ℝ, 0 < δ → ∀ᶠ R in atTop, ∀ σ x, x ∉ M.Z σ → M.r σ x ≤ ℓ → |g R σ x| ≤ δ) :
    Tendsto (fun R => M.int (P R) (g R)) atTop (𝓝 0) := by sorry
