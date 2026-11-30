-- Prove2me | Theorems.hex_a9.hex_3c.Thm_GlobalTheory_EigenGerm_dof_baseChange
-- name    : GlobalTheory.EigenGerm.dof_baseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:01:46.485741+00:00
-- url     : https://prove2.me/theorems/a93cfca6-04fa-5b56-982f-733fe8da0052
-- title:
--   Eigen Germ: dof base Change
-- statement:
--   The Eigen Germ construction uses the dof base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffDofSubMem.lean#L82-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffDofSubMem.lean#L82-L181

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SubstMapAlgebraMap
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.JetSer
open ReciprocityTheory.ChartRestriction.G.Out (scal resTop)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
variable {V R : Type} [CommRing V] [CommRing R] [Algebra V R]

theorem GlobalTheory.EigenGerm.dof_baseChange (hJ : JetAlgSt) (hRep : RepSt) (hSer : SerSt) [IsLocalRing V]
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ} {x : Fam G (Fin d)} (hx : IsUnivChart G d x)
    (Gl : FGLaw V d) (hGl : IsLawOf x Gl.F) {U : G.left.Opens} (hU : ⊤ ≤ η[G].left ⁻¹ᵁ U) {l : ℕ}
    (s : Fin l → Γ(G.left, U)) (S : Fin l → PS V 1 d) (hS : ∀ i, IsSer1 x U (s i) (S i)) (c : Fin l → R)
    (v : Fin d → R) (y : R) (φ : JetR V (Fin d) 1 →ₐ[V] DualNumber R)
    (hφ : ∀ i, φ (zR 1 i) = TrivSqZeroExt.inr (v i))
    (H : ∀ (A : Type) [CommRing A] [Algebra V A] (θ : DualNumber R →ₐ[V] A) (r : sp (R₀ := V) A ⟶ G),
      ⊤ ≤ r.left ⁻¹ᵁ U → ⊤ ≤ (r * (spMap θ ≫ spMap φ ≫ x 1)).left ⁻¹ᵁ U →
      ∑ i, θ (TrivSqZeroExt.inl (c i)) * fnVal (r * (spMap θ ≫ spMap φ ≫ x 1)).left U (s i) =
        θ (1 + TrivSqZeroExt.inr y) * ∑ i, θ (TrivSqZeroExt.inl (c i)) * fnVal r.left U (s i)) :
    Dof (fun i => MvPowerSeries.map (algebraMap V R) (Gl.F i)) v
        (∑ i, C (c i) * MvPowerSeries.map (algebraMap V R) (S i)) =
      C y * ∑ i, C (c i) * MvPowerSeries.map (algebraMap V R) (S i) := by sorry
