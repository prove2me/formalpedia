-- Prove2me | Theorems.hex_5e.hex_fe.Thm_GlobalTheory_SlopeRec_facWith_main
-- name    : GlobalTheory.SlopeRec.facWith_main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:05:18.168483+00:00
-- url     : https://prove2.me/theorems/5efe747e-114e-5578-b28d-8258df082746
-- title:
--   Slope Rec: fac With main
-- statement:
--   The Slope Rec construction uses the fac With main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FacWithCsNonneg.lean#L115-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FacWithCsNonneg.lean#L115-L115

import Mathlib
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HalfLatticeTypes
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_ValForm_main
import Theorems.hex_93.hex_40.Thm_GlobalTheory_WeightOrderLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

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
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P) {T : Par D} {j : ℕ} {l : Level T.H}
  {Xo : Moduli (T.Dw j) l} {c : Coeff l} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
  (dict : ∀ σ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r)
variable [StarRing c.F] (h : T.Pins) (hj : InR D j) (CI C2 : ℝ) (Vs : ValFam Xo c) (Hb : Type) [Fintype Hb]
  (NN : Submodule (𝓞 c.F) (cuspW Xo c U (gKap T j)))
  (Ph : cuspW Xo c U (gKapMinus T j) →ₗ[c.F] (Hb → cuspW Xo c U (gKap T j)))
  (e : cuspW Xo c U (gKap T j) →ₗ[c.F] cuspW Xo c U (gKap T j)) (g : ℕ)
local notation "𝐅" => facWith Q U dict h hj CI C2 Vs Hb NN Ph e g

theorem GlobalTheory.SlopeRec.facWith_main : (𝐅).main = ∑ τ, ((pp D j : ℝ) - qq D j) * wj D j τ * L.logOm := by sorry
