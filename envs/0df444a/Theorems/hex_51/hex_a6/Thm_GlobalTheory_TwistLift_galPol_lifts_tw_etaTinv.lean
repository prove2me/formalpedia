-- Prove2me | Theorems.hex_51.hex_a6.Thm_GlobalTheory_TwistLift_galPol_lifts_tw_etaTinv
-- name    : GlobalTheory.TwistLift.galPol_lifts_tw_etaTinv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T09:10:11.723788+00:00
-- url     : https://prove2.me/theorems/51a66d3e-13e2-5389-9a77-00d7dfdc2fa2
-- title:
--   Twist Lift: gal Pol lifts tw eta Tinv
-- statement:
--   The Twist Lift construction uses the gal Pol lifts tw eta Tinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdXSubCScaleMemLifts.lean#L52-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdXSubCScaleMemLifts.lean#L52-L95

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_88.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationFixedLattice
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_7c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdXSubCScaleMemLifts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistLift
open Polynomial

theorem GlobalTheory.TwistLift.galPol_lifts_tw_etaTinv : ∀ (D : D7) (cf : CharFrame D), GlobalTheory.HeightCounting.CharSide D cf → ValLL0 D cf → ∀ π : D.naut.CG D.R.r, (∀ᶠ w in Filter.cofinite, galPol D.naut (D.naut.lpTw (D.naut.locG π w) ((1 - (D.R.r : ℝ)) / 2)) ∈ Polynomial.lifts (embLL0 D)) → ∀ᶠ w in Filter.cofinite, galPol D.naut (D.naut.lpTw (D.naut.locG (D.naut.tw π D.naut.etaTinv) w) ((1 - (D.R.nV : ℝ)) / 2)) ∈ Polynomial.lifts (embLL0 D) := by sorry
