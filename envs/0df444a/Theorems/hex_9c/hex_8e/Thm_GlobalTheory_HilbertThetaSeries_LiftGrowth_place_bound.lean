-- Prove2me | Theorems.hex_9c.hex_8e.Thm_GlobalTheory_HilbertThetaSeries_LiftGrowth_place_bound
-- name    : GlobalTheory.HilbertThetaSeries.LiftGrowth.place_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:11:54.484175+00:00
-- url     : https://prove2.me/theorems/9c8e2e69-37b4-5212-bf5f-fd615bf100cf
-- title:
--   Lift Growth: place bound
-- statement:
--   The Lift Growth construction uses the place bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/AdelicLiftHasModerateGrowth.lean#L21-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/AdelicLiftHasModerateGrowth.lean#L21-L69

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_fb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_RationalGL2InfiniteFiniteFactor
import Definitions.hex_58.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_AdelicLiftHasModerateGrowth
import Theorems.hex_8e.hex_1a.Thm_Formalism_BranchingDeterminantCap_GoodDualLattice_denom
import Theorems.hex_66.hex_95.Thm_Formalism_DivisionValues_GluingInclusion_denom
import Theorems.hex_f1.hex_28.Thm_Formalism_DivisionValues_OperatorNormFrames_place_bound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_denom
import Theorems.hex_2e.hex_49.Thm_Formalism_LogVandermondeBounds_StandardLattice_place_bound
import Theorems.hex_1a.hex_94.Thm_Formalism_SA_P_place_bound
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom
import Theorems.hex_26.hex_95.Thm_PIW_AdelClassFin_DictGen_denom
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LiftGrowth
open UpperHalfPlane hiding I
open GlobalTheory.HilbertThetaSeries.SlashCocycle

theorem GlobalTheory.HilbertThetaSeries.LiftGrowth.place_bound (x : GL (Fin 2) ℝ) (hp : 0 < (x.det : ℝ)) (H : ℝ) (hx : ∀ i j, |x i j| ≤ H)
    (hy : ∀ i j, |(x⁻¹ : GL (Fin 2) ℝ) i j| ≤ H) :
    |(x.det : ℝ)| ≤ (2 * H) ^ 2 ∧ ‖denom x UpperHalfPlane.I‖⁻¹ ≤ 2 * H ∧
      (1 + ‖((x • UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2) / (x • UpperHalfPlane.I : ℍ).im ≤ (2 * H) ^ 4 := by sorry
