-- Prove2me | Theorems.hex_af.hex_09.Thm_GRHReadable_New_isCuspidalAt_convIndicator_tupleIdem
-- name    : GRHReadable.New.isCuspidalAt_convIndicator_tupleIdem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:48.59154+00:00
-- url     : https://prove2.me/theorems/af095640-31c8-53a9-a20a-84815f8d8481
-- title:
--   GRHReadable.New.isCuspidalAt_convIndicator_tupleIdem: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.Polynomial.GRHReadable.New`, with `open GRHReadable`, `open _root_.NumberField _root_.MonoidAlgebra _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiplicative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial`):
--
--   ```lean
--   theorem isCuspidalAt_convIndicator_tupleIdem [hw : IsConjApart w]
--       {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
--       {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
--       {c : ∀ i : ι, (ResField (w i))[X]} {x : ι}
--       (hc : IsLabel (Fintype.card n) (c x)) (hc_irr : Irreducible (c x)) (b : ℂ[Gf E n]) :
--       IsCuspidalAt (hw.star_ne x x) (convIndicator hK_open hK_compact
--         (b * mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1)
--           (tupleIdem n c)))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField` and `GRHReadable.New.instFiniteResField` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.stdLevel` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.IsConjApart` and `GRHReadable.New.liftResidue` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.levelOf` (definitions bundle `GRHReadableT035` of this split); `GRHReadable.New.tupleIdem` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.TestFunction` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.convIndicator` (definitions bundle `GRHReadableT090` of this split); `GRHReadable.New.IsCuspidalAt` (definitions bundle `GRHReadableT124` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Data.exists_normDet_goodLift_sq_eq`, `GRHReadable.New.Data.targetDim_eq_finrank_goodForms_spaceW`, `GRHReadable_New_Data_trace_heckeOnGood_eq` and `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.NumberField _root_.MonoidAlgebra _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiplicative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial

namespace New

variable {E n ι : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : ι → FinPlace E} [Fintype ι]

variable [DecidableEq ι]

theorem isCuspidalAt_convIndicator_tupleIdem [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {c : ∀ i : ι, (ResField (w i))[X]} {x : ι}
    (hc : IsLabel (Fintype.card n) (c x)) (hc_irr : Irreducible (c x)) (b : ℂ[Gf E n]) :
    IsCuspidalAt (hw.star_ne x x) (convIndicator hK_open hK_compact
      (b * mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1)
        (tupleIdem n c))) := by
  sorry

end New
end GRHReadable
end
