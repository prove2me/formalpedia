-- Prove2me | Theorems.hex_78.hex_4f.Thm_GlobalTheory_GSep_DeepDivG_yK_th_eq
-- name    : GlobalTheory.GSep.DeepDivG.yK_th_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:29:55.018279+00:00
-- url     : https://prove2.me/theorems/784fb1df-838c-5105-ab2a-f17da2dcb91a
-- title:
--   Deep Div G: y K th eq
-- statement:
--   The Deep Div G construction uses the y K th eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTowerDividingLabelStaysDividing.lean#L56-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTowerDividingLabelStaysDividing.lean#L56-L81

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_63.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThNeZero
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupDividingLabelPersistsDeeperLevel
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivTorsion
import Definitions.hex_e6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTowerDividingLabelStaysDividing
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.DeepDivG
variable {I : Type} {X₁ : GSet} {z₁ : X₁.M.Z} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)} {x₀ : X₁.S.Gam}
  {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {ev : X₁.M.Z.presheaf.stalk z₁ →+* V}
  {X : Type} [AddCommGroup X] {t : X → V} {δ : I → X → X}

theorem GlobalTheory.GSep.DeepDivG.yK_th_eq (hd : X₁.M.Div X₁.S.th x₀ z₁) (𝔪 : GMem X₁ z₁ act V ev X t δ) (a : X₁.S.Gam)
    (s : X₁.M.Z.presheaf.stalk z₁) (hs : X₁.M.stalkHom z₁ s = X₁.S.th a / X₁.S.th x₀) :
    𝔪.yK ⟨X₁.S.th a, X₁.S.th_mem a⟩ = algebraMap V (FractionRing V) (ev s) * 𝔪.yK ⟨X₁.S.th x₀, X₁.S.th_mem x₀⟩ := by sorry
