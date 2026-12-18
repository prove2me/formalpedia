-- Prove2me | Theorems.hex_6d.hex_5a.Thm_GlobalTheory_ShFam_lbIso_polPull
-- name    : GlobalTheory.ShFam.lbIso_polPull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:04.62292+00:00
-- url     : https://prove2.me/theorems/6d5a276d-9add-59e2-a6b7-9071be40e23a
-- title:
--   Sh Fam: lb Iso pol Pull
-- statement:
--   The Sh Fam construction uses the lb Iso pol Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LbIsoPolPull.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LbIsoPolPull.lean#L13-L44

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_8a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIsoStatement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagBoundaryIsoStatement
import Definitions.hex_90.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelationStatement
import Definitions.hex_74.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivialStatement
import Definitions.hex_17.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoPolPull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff

theorem GlobalTheory.ShFam.lbIso_polPull : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp), LBIso ((Φ.C k).Y.lb ((∑ x : DV.Rt D.what₂.Tau N, (if (x.2 : ℕ) < j then 0 else 2 * s.T.m0 : ℕ) • divOf (Φ.C k) (rootExp S x)) - bdPull Φ k)) ((polLB s.T).pull ((Φ.C k).π ≫ genι s.T.Z)) := by sorry
