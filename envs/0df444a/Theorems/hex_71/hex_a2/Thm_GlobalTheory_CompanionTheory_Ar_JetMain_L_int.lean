-- Prove2me | Theorems.hex_71.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_L_int
-- name    : GlobalTheory.CompanionTheory.Ar.JetMain.L_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:40:40.407032+00:00
-- url     : https://prove2.me/theorems/71a286f9-902c-53e1-a717-b564f9a9cf82
-- title:
--   Jet Main: L int
-- statement:
--   The Jet Main construction uses the L int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralJetBasis.lean#L102-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralJetBasis.lean#L102-L205

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_29.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationHolUnifTangentStatement
import Definitions.hex_69.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IteratedDerivativeFactorStatement
import Definitions.hex_05.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlapStatement
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4d.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.JetMain
open Filter

theorem GlobalTheory.CompanionTheory.Ar.JetMain.L_int : ∀ (R K A : Type) [CommRing R] [Field K] [CommRing A] [IsLocalRing A] [Algebra R K] [Algebra R A] [Algebra A K] [IsScalarTower R A K] (G : Over (Sp R)) [GrpObj G] (P : RigLB G) (v₀ : epsAt (𝟙 (Sp R)) ⟶ G) (hv₀ : IsTanAt G (𝟙 (Sp R)) v₀) (n r : ℕ) (s : Fin r → Out.H0 P.L n) (i₀ : P.L.ι) (V : G.left.Opens) (hV : IsAffineOpen V) (hle : V ≤ LB.wchart P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => i₀)) (h₀ : ⊤ ≤ (spMap (algebraMap R K) ≫ (eSec G : Sp R ⟶ G.left)) ⁻¹ᵁ V) (hr : ⊤ ≤ (spMap (algebraMap R K)) ⁻¹ᵁ (P.L.pull (eSec G)).U (fun _ => i₀)) (i : ℕ) (c : Fin r → R), (∀ k < i, ∑ j, algebraMap R K (c j) * ev (spMap (algebraMap R K) ≫ (eSec G : Sp R ⟶ G.left)) V h₀ ((der v₀ hv₀ hV)^[k] ((G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) = 0) → ∃ b : A, algebraMap A K b * ev (spMap (algebraMap R K)) _ hr (P.rig.s fun _ => i₀).val ^ n = ∑ j, algebraMap R K (c j) * ev (spMap (algebraMap R K) ≫ (eSec G : Sp R ⟶ G.left)) V h₀ ((der v₀ hv₀ hV)^[i] ((G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) := by sorry
