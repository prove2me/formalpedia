-- Prove2me | Theorems.hex_94.hex_4b.Thm_GlobalTheory_Mum_RosComp_ros_value
-- name    : GlobalTheory.Mum.RosComp.ros_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:26:15.692204+00:00
-- url     : https://prove2.me/theorems/944b8d77-75f6-514a-a266-d31d95ddcb35
-- title:
--   Ros Comp: ros value
-- statement:
--   The Ros Comp construction uses the ros value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorComponentsTorusExtension.lean#L261-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorComponentsTorusExtension.lean#L261-L348

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_01.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtRelVIff
import Definitions.hex_78.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjTensorPowerIntMatrixEndomorphism
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorComponentsTorusExtension
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.RosComp
open GlobalTheory.TensRosati
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {N N' : NumD F}

theorem GlobalTheory.Mum.RosComp.ros_value (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') (A A' : Matrix (Fin r) (Fin r) ℤ)
    (h : A.transpose * (W + W.transpose) = (W + W.transpose) * A') (f g : D'.P.A ⟶ D'.P.A)
    (hf : letI := D.P.isAb.comm; ∀ i, f ≫ T.pr i = ∏ j, T.pr j ^ A i j)
    (hg : letI := D.P.isAb.comm; ∀ i, g ≫ T.pr i = ∏ j, T.pr j ^ A' i j)
    (ρ : N'.A → N'.A → F) (hρ : TensRos.RosVT T ν ν' f g ρ) (a b : N'.A) (χ χ₁ : Fin r → N.X) (gs : Fin r → N.Gt)
    (ha : ∀ j, TensTor.cmp T ν ν' a j = N.c (χ j)) (hb : ∀ j, TensTor.cmp T ν ν' b j = (gs j).b)
    (h₁ : ∀ i, χ₁ i = ∑ k, A i k • χ k) :
    ρ a b * (PVu W χ₁ gs : Fˣ) = (PVu W χ (fun i => ∏ k, gs k ^ A' i k) : Fˣ) := by sorry
