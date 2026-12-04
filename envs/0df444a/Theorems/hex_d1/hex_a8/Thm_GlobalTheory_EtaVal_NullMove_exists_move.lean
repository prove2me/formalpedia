-- Prove2me | Theorems.hex_d1.hex_a8.Thm_GlobalTheory_EtaVal_NullMove_exists_move
-- name    : GlobalTheory.EtaVal.NullMove.exists_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:42:06.885587+00:00
-- url     : https://prove2.me/theorems/d1a86675-bd49-5061-939b-54bb825551df
-- title:
--   Null Move: exists move
-- statement:
--   The Null Move construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormalisedThetaConstantOfUniversalOriginValue.lean#L94-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormalisedThetaConstantOfUniversalOriginValue.lean#L94-L155

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormalisedThetaConstantOfUniversalOriginValue
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaVal GlobalTheory.EtaVal.NullMove
open GlobalTheory.TranslMove GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} {L₀ : LB G.left} {L₁ : LB A.left}

theorem GlobalTheory.EtaVal.NullMove.exists_move [IsCommMonObj G] [IsCommMonObj A] (hp : IsGrpPullback A G f φ)
    {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left} {M₀ : RigLB G} (hL₁ : L₁.IsLB)
    {ρ : LB.Gen (L₁.pull (eSec A))} {w : LB.Iso L₁ (M₀.L.pull φ)} (hw : w.IsGen)
    {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
    (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
    (hρ : PMaps w (K := PUnit) (fun _ => eSec A) (fun _ => eSec G) (fun _ => 1) ρ M₀.rig f) (N : ℕ)
    (hk : ∀ θ : ThetaGrp A L₁ ((N : ℤ) ^ 2) T, θ.pt ^ (N ^ 2) = 1)
    {s₀ : LB.Sec (LPow G M₀.L 1 T₀)} {s : LB.Sec (LPow A L₁ 1 T)} (hs : SecRel w Ψ s₀ s)
    {x : T ⟶ A} {y y' : T₀ ⟶ G} (hx : τ ≫ y.left = x.left ≫ φ)
    {F₀ : LB.Sec (LPow G M₀.L ((N : ℤ) ^ 2) T₀)} (H : IsVtOver G M₀ N (fun t => t = y) s₀ y' F₀)
    {v : Γ(T₀.left, ⊤)} (hv : IsValueAt G M₀.L ((N : ℤ) ^ 2) F₀ 1 (rigT G M₀.L M₀.rig T₀ ((N : ℤ) ^ 2)) v)
    {k : ℤ} (hN : (N : ℤ) ^ 2 = k) :
    ∃ (t : LB.Sec (LPow A L₁ k T))
      (α : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![(snd T A).left, (snd T A ^ N).left] ![k, -1]))
      (s₁ : LB.Sec (LPow A L₁ k T)) (θ : ThetaGrp A L₁ k T),
      α.IsGen ∧ LB.Gen.Corr L₁ _ _ _ _ (LB.pullGen L₁ _ _ α (ptSecT A 1).left) (rigT A L₁ ρ T (k - 1)) ∧
      IsTwistPull A L₁ (mulT A T N) (snd T A ^ N) (lift_snd _ _) k 1 α s s₁ ∧
      SymLift A L₁ k (N ^ 2) x θ ∧ IsActOf A L₁ k θ s₁ t ∧
      ∀ z J, Good L₁ z J → sv A t (ptSecT A 1).left z J = gs τ z ⊤ v * (val (rigT A L₁ ρ T k) (𝟙 _) z J).val := by sorry
