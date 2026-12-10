-- Prove2me | Theorems.hex_89.hex_af.Thm_GRHReadable_New_Selmer_normalisedRep_quadratic_on_inertia
-- name    : GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:25.383105+00:00
-- url     : https://prove2.me/theorems/89afaf9b-c494-5d3a-bfcd-08452d94b66b
-- title:
--   GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Matrix.GRHReadable.New.GaloisRep.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.Fact _root_.IsAlgClosed`, `open _root_.Multiset hiding card`, `open scoped _root_.NumberField`):
--
--   ```lean
--   lemma normalisedRep_quadratic_on_inertia [DecidableEq n] [Nonempty n] (hc : IsLiftSetting O c ϑ)
--       (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)}
--       {H : FinPlace D.E → ℂ[X]} {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H)
--       (hR : Attached H R) (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) :
--       ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
--         ((normalisedRep O R g).val - ϑ.invAvatar g • 1) * ((normalisedRep O R g).val - 1) = 0
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.stdSpace` and `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.inertiaAbove` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.IsAuxiliary` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.IsEigenform` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.GaloisRep.Attached` (definitions bundle `GRHReadableT116` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.columnCount` and `GRHReadable.New.DescentPair.detExp` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.badPlaces` and `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.TameChar.invAvatar` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Selmer.IsLiftSetting` and `GRHReadable.New.Selmer.normalisedRep` (definitions bundle `GRHReadableT176` of this split); `GRHReadable.New.Selmer.HasTwistParahoricType` (definitions bundle `GRHReadableT184` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.denominatorLe_clearingBound` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176
import Definitions.hex_68.hex_58.Def_GRHReadableT184

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.Fact _root_.IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open _root_.Multiset hiding card
open scoped _root_.NumberField

variable {ℓ : ℕ} [hp : ThePrime ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

variable [PadicIso ℓ]
  {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

lemma normalisedRep_quadratic_on_inertia [DecidableEq n] [Nonempty n] (hc : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)}
    {H : FinPlace D.E → ℂ[X]} {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H)
    (hR : Attached H R) (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) :
    ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O R g).val - ϑ.invAvatar g • 1) * ((normalisedRep O R g).val - 1) = 0 := by
  sorry

end New.Selmer
end GRHReadable
end
