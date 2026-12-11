-- Prove2me | Theorems.hex_c8.hex_c6.Thm_GlobalTheory_HeightCounting_FormsStep_second_step
-- name    : GlobalTheory.HeightCounting.FormsStep.second_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:52:48.354622+00:00
-- url     : https://prove2.me/theorems/c8c60c07-c7f8-518c-8e88-61a03df5a3c6
-- title:
--   Forms Step: second step
-- statement:
--   The Forms Step construction uses the second step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowCuspMultiplicityInput.lean#L32-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowCuspMultiplicityInput.lean#L32-L191

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_99.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisRepFamilyBoundedStatement
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeightDataIntegralStatement
import Definitions.hex_96.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanningStatement
import Definitions.hex_b4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversalStatement
import Definitions.hex_a8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLatticeStatement
import Definitions.hex_a2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSignatureDataSpanStatement
import Definitions.hex_0f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBasisFreeModulePlaceStatement
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeComparisonUnitAtFrobeniusEqDeltaStatement
import Definitions.hex_c8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistLiftFormsEqBaseChangeRationalDatumFormsStatement
import Definitions.hex_ad.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlaceStatement
import Definitions.hex_05.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericUnipotentCharacterAtSideEqThetaSideStatement
import Definitions.hex_54.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalCharacterAdmissibleConductorInertiaSurjStatement
import Definitions.hex_49.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverLStatement
import Definitions.hex_0d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesOverRealSubfieldSplitStatement
import Definitions.hex_b7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowCuspMultiplicityInput
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
attribute [local instance] algKkT
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.HeightCounting.FormsStep.second_step : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (S : RatDat D.ntw) (In : RatIn D S) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (M : MtFam D) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E) (Q : D.what₂.places.Pl → Finset (PlE D.host)), MtInput D M tup Q → (∀ v, NG.OverPl (Pq v) v) → GalEx D → RowCusp D A.row → GlobalTheory.RowTie.ChebSplit D.nd → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → ∃ c0 : Big D, ∀ (b0 b1 : Big D) (Sx : Finset (PlE D.host)) (T : TwR D.LL0 D.nd) (Sp : RingSpec D cf b0 b1 Sx T), (∀ (l : ℕ) [Fact l.Prime] j, (c0 l j).1 ≤ (b0 l j).1) → In.Sb ⊆ Sx → (∀ P P', P ∈ Sx → IsConjPl D.host P P' → P' ∈ Sx) → (∀ p ∈ low, placesOver D.host.E p ⊆ ↑Sx) → ∃ (F : TwF T) (ex : NExp D.R D.host D.what₂ D.LL0 D.nd (T.ntw A.bare F (TwL.empty T))) (h0 : _), (∀ i j b, (ex.Bsup i j b).FG ∧ Submodule.span (FractionRing ((T.ntw A.bare F (TwL.empty T)).O i)) (ex.Bsup i j b : Set (ex.Fm i j b)) = ⊤) ∧ ∀ th, Nonempty (SideB (⟨T.ntw A.bare F (TwL.empty T), ex, h0, th, Sp.br, Sp.br_ind⟩ : TwNew D).toD7 ((⟨T.ntw A.bare F (TwL.empty T), ex, h0, th, Sp.br, Sp.br_ind⟩ : TwNew D).cf cf) ((⟨T.ntw A.bare F (TwL.empty T), ex, h0, th, Sp.br, Sp.br_ind⟩ : TwNew D).row A.row) low Pq ((⟨T.ntw A.bare F (TwL.empty T), ex, h0, th, Sp.br, Sp.br_ind⟩ : TwNew D).rat S) In.hL In.eig In.θ) := by sorry
