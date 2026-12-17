-- Prove2me | Theorems.hex_d1.hex_7a.Thm_GlobalTheory_NormPeriods_exists_extend
-- name    : GlobalTheory.NormPeriods.exists_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:31:14.342383+00:00
-- url     : https://prove2.me/theorems/d17a4364-8f35-551a-8eb7-a3a581f482d3
-- title:
--   Norm Periods: exists extend
-- statement:
--   The Norm Periods construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPeriodMapExists.lean#L122-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPeriodMapExists.lean#L122-L159

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_0e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCInfOfIsDualRiemann
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamily
import Definitions.hex_6b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticLocalLatticeBasis
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPeriodMapExists
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_AbLaw_CechOne_exists_extend
import Theorems.hex_cf.hex_18.Thm_GlobalTheory_ArcPoint_exists_extend
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_Ex_ExtModel_exists_extend
import Theorems.hex_c8.hex_96.Thm_GlobalTheory_FamAut_exists_extend
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FamIntAt_exists_extend
import Theorems.hex_a9.hex_b1.Thm_GlobalTheory_LN_GenericPoint_exists_extend
import Theorems.hex_57.hex_af.Thm_GlobalTheory_ModelFacts_exists_extend
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_PeriodChart_exists_extend
import Theorems.hex_d5.hex_55.Thm_GlobalTheory_QuasiAffineTorus_exists_extend
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_TorsFrameInt_exists_extend
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_UnramTorsion_exists_extend
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Real CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionForm
open Filter Topology GlobalTheory.HermFrame GlobalTheory.ShFam.Hor.LogCh
open scoped ComplexOrder
open GlobalTheory GlobalTheory.NormPeriods
variable {g : ℕ}

theorem GlobalTheory.NormPeriods.exists_extend {n : ℕ} {B : Set (Fin n → ℂ)} {K : (Fin n → ℂ) → Set (Fin g → ℂ)} {b₀ : Fin n → ℂ}
    (hK : IsLatFam B K) (hb₀ : b₀ ∈ B) {β : Fin g ⊕ Fin g → Fin g → ℂ} (hβ₁ : LinearIndependent ℝ β)
    (hβ₂ : ∀ w, w ∈ K b₀ ↔ ∃ m : Fin g ⊕ Fin g → ℤ, w = ∑ j, m j • β j) :
    ∃ p : (Fin n → ℂ) → Fin g ⊕ Fin g → Fin g → ℂ, p b₀ = β ∧ (∀ j, AnalyticAt ℂ (fun b => p b j) b₀) ∧
      ∀ᶠ b in 𝓝 b₀, ∀ w, w ∈ K b ↔ ∃ m : Fin g ⊕ Fin g → ℤ, w = ∑ j, m j • p b j := by sorry
