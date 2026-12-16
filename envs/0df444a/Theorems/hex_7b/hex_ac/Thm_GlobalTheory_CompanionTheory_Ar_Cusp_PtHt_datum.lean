-- Prove2me | Theorems.hex_7b.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_datum
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:40.260524+00:00
-- url     : https://prove2.me/theorems/7bacea55-24cc-5a9c-91b5-7a7def7f054b
-- title:
--   Pt Ht: datum
-- statement:
--   The Pt Ht construction uses the datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionHeight.lean#L71-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionHeight.lean#L71-L119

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
import Theorems.hex_b4.hex_ea.Thm_Formalism_L2_Geo_Dat_j_le_N
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.CompanionTheory.Ar.RootHt.PullVal

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.datum (hG : Top.Given) (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E)
    (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l)
    (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)]
    [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ)
    (Or : CptOrigin Y S₀ Dc Hd) (L : Type) [Field L] [NumberField L] (zL : Sp L ⟶ Or.𝔐.X) (w : (Σ k, J k) → L)
    (hw : CoordsAt Or.𝔐.ξ Dc.y zL w) :
    ∃ (cc : (k : K) → J k) (f : Ω) (b : ∀ τ, Fin Dc.N → W τ) (u : Ω) (uL : L)
      (s : CMType H → Fin (Dc.N - Dc.j) → Or.𝔐.Li),
      (∀ k, w ⟨k, cc k⟩ ≠ 0) ∧
      (∀ τ, IsAdaptedFrame Dc.y (Dc.W τ) (Hd.F τ) Dc.j_le_N cc f (b τ)) ∧ IsUnitOn Dc.y cc f u ∧
      Hd.Λ = (u * chartMono Dc.y cc Hd.aMu) • PiTensorProduct.tprod Ω (fun τ => quotWedge (Hd.F τ) Dc.j_le_N (b τ)) ∧
      uL ≠ 0 ∧ ValAt Or.𝔐.ξ zL u uL ∧ (∀ e : L →+* ℂ, InFrameDomain Dc.y cc f fun p => e (w p)) ∧
      (∀ e : L →+* ℂ, valAt Dc.y u (fun p => e (w p)) = e uL) ∧
      (∀ τ k, s τ k ∈ Or.𝔐.Vgen (Or.sm τ) ∧ Or.i τ (b τ (tailIdx Dc.j_le_N k)) - s τ k ∈ Or.𝔐.Vgen (Or.bg τ)) ∧
      ∀ τ, (Or.𝔐.V (Or.sm τ)).IsFrameAt (s τ) ⟨centre zL, Or.𝔐.all _⟩ := by sorry
