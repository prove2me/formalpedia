-- Prove2me | Theorems.hex_7a.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_g_height
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.g_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:46:29.898484+00:00
-- url     : https://prove2.me/theorems/7aa97a8b-f720-57c8-8a65-3744951c400e
-- title:
--   Pt Ht: g height
-- statement:
--   The Pt Ht construction uses the g height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionHeight.lean#L162-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionHeight.lean#L162-L426

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_8f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightRightStatement
import Definitions.hex_09.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDatumDegreeSumStatement
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactDatumIntersectionStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_ff.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormula
import Definitions.hex_54.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocal
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralPointAltBis
import Definitions.hex_c5.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralLatticeStatement
import Definitions.hex_7e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataAbelianPartBoundStatement
import Definitions.hex_85.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompatStatement
import Definitions.hex_41.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorLatticeCoordDegreeStatement
import Definitions.hex_7f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFromLocalMatricesStatement
import Definitions.hex_f6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionHeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.g_height : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (B : ℕ) (L : Type) [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ Or.𝔐.X) (P : AbPart Or.𝔐.t (spMap (algebraMap (𝓞 L) L) ≫ z)) (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (MV : LieModel P.tK.G (𝟙 (Sp L)) V) (A : LinPt E L (CMType H) V) (w : (Σ k, J k) → L) (r k : ℕ) (v : Fin r → V) (q : CMType H → Fin k → A.Λ), Or.Good → CoordsAt Or.𝔐.ξ Dc.y (spMap (algebraMap (𝓞 L) L) ≫ z) w → Or.𝔐.IsLinPtOf z P MV A → IsOFamily A.ρ A.I v → (∀ τ, A.IsAdapted (Or.sm τ) v (q τ) ∧ ∀ i, (q τ i : V) ∈ A.eig (Or.sm τ)) → ∃ x : (L →+* ℂ) → ℝ, (∀ e : L →+* ℂ, Or.PhiWeight (spMap e ≫ spMap (algebraMap (𝓞 L) L) ≫ z) (fun p => e (w p)) (x e)) ∧ Ht.ptHt (fun k => (muTwDeg Hd B k : ℝ)) (twW (D := Dc) B fun _ => 0) L w + (∑ e : L →+* ℂ, x e) / Module.finrank ℚ L = -A.phiDeg Or.sm (fun τ => Or.𝔐.FibLat (Or.𝔐.VS (S₀ ∪ Dc.SB B) (Or.sm τ)) z P MV) v q := by sorry
