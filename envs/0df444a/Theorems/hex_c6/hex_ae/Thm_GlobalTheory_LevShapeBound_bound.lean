-- Prove2me | Theorems.hex_c6.hex_ae.Thm_GlobalTheory_LevShapeBound_bound
-- name    : GlobalTheory.LevShapeBound.bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:55:48.529483+00:00
-- url     : https://prove2.me/theorems/c6ae2908-7bb6-59e4-bdd6-be2e3441db51
-- title:
--   Lev Shape Bound: bound
-- statement:
--   The Lev Shape Bound construction uses the bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpectedShapeLevelIntegralAndUnipotentAtTypePlac.lean#L45-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpectedShapeLevelIntegralAndUnipotentAtTypePlac.lean#L45-L84

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpectedShapeLevelIntegralAndUnipotentAtTypePlac
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_8f.hex_c8.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_bound
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_MemLoc_CrisMap_bound
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_04.hex_38.Thm_GlobalTheory_ZH_WeightBound_bound
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_64.hex_44.Thm_PI_PoleLengthCount_bound
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.LevShapeBound

theorem GlobalTheory.LevShapeBound.bound : ∀ (D : D7) (η : HChar D.host.E) (J : Subgroup (GAf D.host.E D.R.nV)), GPlaces D → GrpShape D η J → ∀ κ ∈ J, κ ∈ Umax D.host.E D.R.nV ∧ ∀ k v (s : SplitPlace D.host.E), s.w = D.naut.plGw k v → NG.UniRT s D.R.r (s.loc _ κ) := by sorry
