-- Prove2me | Theorems.hex_ad.hex_7b.Thm_GlobalTheory_ArchLim_CurvFam_cHess_pull
-- name    : GlobalTheory.ArchLim.CurvFam.cHess_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:04:00.650068+00:00
-- url     : https://prove2.me/theorems/ad7b245f-56a1-5240-a940-1536f133bfb0
-- title:
--   Curv Fam: c Hess pull
-- statement:
--   The Curv Fam construction uses the c Hess pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L157-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L157-L174

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_60.hex_ab.Thm_GlobalTheory_GradedLines_hp
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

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
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open Matrix Filter Topology GlobalTheory.HermFrame ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FinChart
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ComplexOrder ContDiff

theorem GlobalTheory.ArchLim.CurvFam.cHess_pull {n e : ℕ} {p : (Fin e → ℂ) → ℝ} {φ : V n → Fin e → ℂ} {f : V n → ℝ} {u : V n} (hφ : AnalyticAt ℂ φ u)
    (hp : ContDiffAt ℝ 2 p (φ u)) (h0 : ∀ w, 0 ≤ levi p (φ u) w) (hf : f =ᶠ[𝓝 u] fun v => p (φ v)) :
    (cHess n (fun v => (f v : ℂ)) u).PosSemidef ∧
      ∀ ξ : V n, gnorm (cHess n (fun v => (f v : ℂ)) u) ξ.ofLp = √(levi p (φ u) (fderiv ℂ φ u ξ)) := by sorry
