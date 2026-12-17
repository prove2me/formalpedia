-- Prove2me | Theorems.hex_d4.hex_28.Thm_GlobalTheory_ShFam_Pad_NModel_VPair_exists_finLB
-- name    : GlobalTheory.ShFam.Pad.NModel.VPair.exists_finLB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:31.488963+00:00
-- url     : https://prove2.me/theorems/d428486e-95d1-5e5e-96f6-58472300a973
-- title:
--   VPair: exists fin LB
-- statement:
--   The VPair construction uses the exists fin LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalFirstChernSurjective.lean#L572-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalFirstChernSurjective.lean#L572-L577

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalFirstChernSurjective
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_19.hex_5b.Thm_GlobalTheory_AbLaw_H1Iso_val_res
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_CubeValues_val_res
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_KS_AdjDlog_val_res
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_3c.hex_5f.Thm_GlobalTheory_KS_VertReg_val_res
import Theorems.hex_ea.hex_ad.Thm_GlobalTheory_PowUnif_val_res
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_ShFam_Pad_Code_normal
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_5e.hex_c6.Thm_GlobalTheory_TorsionZero_val_res
import Theorems.hex_ef.hex_49.Thm_GlobalTheory_WeilExp_val_res
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
attribute [instance] NModel.normal NModel.flat
open GlobalTheory.ShFam.Pad.NModel
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Z : NModel O)
open GlobalTheory.ShFam.Pad.NModel.VPair
variable {Z} {P P' P'' : VPair Z}

theorem GlobalTheory.ShFam.Pad.NModel.VPair.exists_finLB (D : Z.VDivZ) : ∃ (M : FinLB Z.X) (t : Γ(toMod M.lb, Z.gen)) (h : ∀ i, IsUnit (coord t i)),
    cls ⟨M.lb, M.isLB, t, h⟩ = D := by sorry
