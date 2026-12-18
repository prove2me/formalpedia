-- Prove2me | Theorems.hex_c9.hex_3d.Thm_GlobalTheory_NefGeneric_isNef_model
-- name    : GlobalTheory.NefGeneric.isNef_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:17.622432+00:00
-- url     : https://prove2.me/theorems/c93d9d18-3dce-5450-8846-238c8cacb455
-- title:
--   Nef Generic: is Nef model
-- statement:
--   The Nef Generic construction uses the is Nef model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOfSemipositiveFibrewise.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOfSemipositiveFibrewise.lean#L40-L51

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_17.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteCurveArithModelClosureStatement
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegreeStatement
import Definitions.hex_3a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerCharLineBundleFibreModpEqRatProjectiveStatement
import Definitions.hex_99.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSurfaceFibreIsProjOverZmodDimLeOneStatement
import Definitions.hex_5a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeNonnegOfCurveDegreeNonnegOverZmodStatement
import Definitions.hex_68.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibrStatement
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSemipositiveFibrewise
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier
  GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechPic
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
open GlobalTheory GlobalTheory.NefGeneric

theorem GlobalTheory.NefGeneric.isNef_model : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (P : TrueGeo.Model Y) (L : HermLB P.p),
    ArInt.NefFib L → IsNef F (L.B.pull P.j) := by sorry
