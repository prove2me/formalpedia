-- Prove2me | Theorems.hex_63.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_exists_sncBase
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.exists_sncBase
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:38.38662+00:00
-- url     : https://prove2.me/theorems/6304b692-2a43-5e8a-adc1-4effddceb670
-- title:
--   Snc Base: exists snc Base
-- statement:
--   The Snc Base construction uses the exists snc Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCoordsOfGenericPoint.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCoordsOfGenericPoint.lean#L152-L166

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_a5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverCoordsExistStatement
import Definitions.hex_aa.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrderStatement
import Definitions.hex_9a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinementStatement
import Definitions.hex_cc.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModelStatement
import Definitions.hex_69.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegularStatement
import Definitions.hex_a8.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFibreProjectiveEmbeddingStatement
import Definitions.hex_50.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointGenericFibreStatement
import Definitions.hex_58.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointMemDenseOpenStatement
import Definitions.hex_a4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointLiftAlongIsoStatement
import Definitions.hex_e2.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothSchemeStalksDomainsStatement
import Definitions.hex_1f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ClosedInProductProjectiveStatement
import Definitions.hex_49.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EveryComponentInSomeChartStatement
import Definitions.hex_0e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsGenerateFunctionFieldStatement
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordChartsMatchRegularStatement
import Definitions.hex_17.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnitsStatement
import Definitions.hex_b2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularRingDeterminesComponentStatement
import Definitions.hex_8a.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularRingsEqualImagesEqualStatement
import Definitions.hex_56.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplexStatement
import Definitions.hex_b7.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsSingleBlockSegreStatement
import Definitions.hex_96.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothOpenImmersionRangeStatement
import Definitions.hex_33.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponentStatement
import Definitions.hex_e2.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSncModelOfPatchesStatement
import Definitions.hex_e6.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsOfGenericPoint
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase

theorem GlobalTheory.CompanionTheory.Ar.SncBase.exists_sncBase : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Ω : Type) [Field Ω] [CharZero Ω] (ξ₀ : Spec (CommRingCat.of Ω) ⟶ Y.X), IsCptGen ξ₀ → ∃ (K : Type) (_ : Fintype K) (J : K → Type) (_ : ∀ k, Fintype (J k)) (y : (Σ k, J k) → Ω) (X : Scheme.{0}) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (f : X ⟶ Y.X) (bd : Ideal (MRing J)), Nonempty K ∧ (∀ q : X, genPt ξ ⤳ q) ∧ CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) ∧ ξ ≫ f = ξ₀ ∧ Cmp.IsSncModel y D.dim bd ∧ ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) w, CoordsAt ξ y z w → (w ∈ mcPts bd ↔ f (centre z) ∉ abLocus Y.t.G) := by sorry
