-- Prove2me | Theorems.hex_51.hex_98.Thm_P2M_GlobalTheory_CompanionTheory_WhitFree_Coefs_hermMap_hermOf__9000aa2366ca
-- name    : P2M_GlobalTheory_CompanionTheory_WhitFree_Coefs_hermMap_hermOf__9000aa2366ca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:31:44.808569+00:00
-- url     : https://prove2.me/theorems/5198ef0b-dc07-571e-a36e-122645e6949b
-- title:
--   P2 M Global Theory Companion Theory Whit Free Coefs herm Map herm Of  9000aa2366ca: P2 M Global Theory Companion Theory Whit Free Coefs herm Map herm Of  9000aa2366ca
-- statement:
--   The P2 M Global Theory Companion Theory Whit Free Coefs herm Map herm Of  9000aa2366ca construction uses the P2 M Global Theory Companion Theory Whit Free Coefs herm Map herm Of  9000aa2366ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/AdelicSiegelWeilCoefficientEq.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/AdelicSiegelWeilCoefficientEq.lean#L50-L52

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasureStatement
import Definitions.hex_c2.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilMeasureStatement
import Definitions.hex_c6.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandardStatement
import Definitions.hex_0d.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSiegelWeilFiniteSetStatement
import Definitions.hex_a6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilConvergentRangeStatement
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_c7.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilProductOverPlacesStatement
import Definitions.hex_fd.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAnyHaarStatement
import Definitions.hex_c5.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianEulerProductStandardStatement
import Definitions.hex_0d.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FubiniFourierHermitianIntegralStatement
import Definitions.hex_59.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeGramIntegralAlmostAllStatement
import Definitions.hex_96.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_HermitianLatticeMemIffEntries
import Definitions.hex_6f.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_AdelicSiegelWeilCoefficientEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.Coefs

theorem P2M_GlobalTheory_CompanionTheory_WhitFree_Coefs_hermMap_hermOf__9000aa2366ca {F E : Type} [Field F] [Field E] [Algebra F E] {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (f : R →ₐ[F] R') (σ : E →ₐ[F] E) {n : ℕ} (T : Matrix (Fin n) (Fin n) E) (hT : ∀ a c, σ (T c a) = T a c) :
    GlobalTheory.CompanionTheory.SiegelND.Coef.hermMap f σ (hermOf R σ T hT) = hermOf R' σ T hT := by sorry

alias «GlobalTheory».«CompanionTheory».«WhitFree».«Coefs».«hermMap_hermOf'» := P2M_GlobalTheory_CompanionTheory_WhitFree_Coefs_hermMap_hermOf__9000aa2366ca
