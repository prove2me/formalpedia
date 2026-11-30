-- Prove2me | Theorems.hex_d7.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_EigValue_isEigFrame_of_frames
-- name    : GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue.isEigFrame_of_frames
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:40.316536+00:00
-- url     : https://prove2.me/theorems/d7769509-8509-5c55-b29e-a18f634c9e59
-- title:
--   Eig Value: is Eig Frame of frames
-- statement:
--   The Eig Value construction uses the is Eig Frame of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentComplexPointTangents.lean#L137-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentComplexPointTangents.lean#L137-L169

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_8f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentComplexPointTangents
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.LieVB

theorem GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue.isEigFrame_of_frames {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {Ω : Type} [Field Ω]
    {ξ : Sp Ω ⟶ X} {V : Type} [AddCommGroup V] [Module Ω V] (M : LieModel G ξ V) (p : Cpt ξ)
    (hinj : Function.Injective (genMap ξ p)) {T : Type} [CommRing T] (θ : X.presheaf.stalk p.1 →+* T) (y : Sp T ⟶ X)
    (hy : spMap θ ≫ X.fromSpecStalk p.1 = y) {Oe : Type} [CommRing Oe] (act : OAct Oe G) (τ : Oe →+* T) {r n : ℕ}
    (e : Fin r → (epsAt (X.fromSpecStalk p.1) ⟶ G)) (e' : Fin n → (epsAt (X.fromSpecStalk p.1) ⟶ G))
    (b : Fin r → V) (v : Fin n → V) (w : Fin n → (epsAt y ⟶ G))
    (hb : ∀ k, M.Extends p (b k) (e k)) (hv : ∀ i, M.Extends p (v i) (e' i))
    (hw : ∀ i, (w i).left = spMap (dualMap θ) ≫ (e' i).left)
    (hbl : LinearIndependent Ω b) (hvl : LinearIndependent Ω v)
    (hs : Submodule.span (regAt ξ p) (Set.range b) = Submodule.span (regAt ξ p) (Set.range v))
    (hu : ∀ u : Fin r → (epsAt y ⟶ G), (∀ k, (u k).left = spMap (dualMap θ) ≫ (e k).left) → IsEigFrame act y τ u) :
    IsEigFrame act y τ w := by sorry
