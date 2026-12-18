-- Prove2me | Theorems.hex_a0.hex_51.Thm_Formalism_L2_DIV_SlopeMaxB_muMax_le_pol
-- name    : Formalism.L2.DIV.SlopeMaxB.muMax_le_pol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:41.055537+00:00
-- url     : https://prove2.me/theorems/a051856b-3fad-5da9-b26e-7fda856bbaa9
-- title:
--   Slope Max B: mu Max le pol
-- statement:
--   The Slope Max B construction uses the mu Max le pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/ValueBounds/SlopeMaxB.lean#L17-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/ValueBounds/SlopeMaxB.lean#L17-L116

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_ae.hex_78.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_ValueBounds_SlopeMaxB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.SlopeMaxB
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts

theorem Formalism.L2.DIV.SlopeMaxB.muMax_le_pol {D : D7} (L : SizeData₂ D) (hS : SizesAt L) (C CTu : ℝ)
    (hTu : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CTu * D.R.m * L.sc.L) (h : LocalQuadraticParts.FrobeniusExpansionCongruence L C) (u : D.what₂.Word) :
    ((D.fm u).lat 0).muMax ≤ |C| * (12 + 2 * |CTu|) * szPol L ^ 4 * L.sc.b := by sorry
