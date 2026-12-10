-- Prove2me | Theorems.hex_d0.hex_77.Thm_GRHReadable_New_Selmer_eventually_exists_inClass_sum_dualDefect_le
-- name    : GRHReadable.New.Selmer.eventually_exists_inClass_sum_dualDefect_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:28.561372+00:00
-- url     : https://prove2.me/theorems/d077db26-3f57-52c9-a63b-b9306ee3c325
-- title:
--   GRHReadable.New.Selmer.eventually_exists_inClass_sum_dualDefect_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.New.CoeffRing.GRHReadable.New.GaloisRep.GRHReadable.New.Lift.GRHReadable.New.Period.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing`, `open _root_.IsDiscreteValuationRing (addVal)`, `open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.GaloisRep in`):
--
--   ```lean
--   lemma eventually_exists_inClass_sum_dualDefect_le {V : DescentPair D.E r n}
--       {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
--       (hc : IsLiftSetting V c ϑ)
--       {J J' : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E r}
--       {ρ : Y → GalRep ℓ D.E n} (h_summand : IsMainSummandLike D t J R)
--       (h_type : ∀ x : Y,
--         IsRepOfType V t J' (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S (ρ x))
--       (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (π : Y) :
--       ∀ᶠ O : CoeffRing ℓ in atTop, ∀ (T T₀ : AbsGal D →* Matrix r r O)
--         (u : Y → AbsGal D →* Matrix n n O),
--         (∀ g : AbsGal D,
--           u π g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦ summandRep T i g)) →
--         (∀ x : Y, IsLatticeIn (ρ x) (u x)) → IsLatticeIn R T₀ →
--         (∀ v ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver v), T g = T₀ g) →
--         ∃ (F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val)))
--           (C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop)
--           (U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ),
--           (∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v)) ∧
--           (∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
--             InClass (F v) (C v) (U v) (localLattice (summandRep T i) v)) ∧
--           ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
--             (dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
--             card r * localDefectBound D ℓ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.ResField` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.decompGroup` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.placeOver` and `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.instFintypeElemFinPlacePlacesDividing` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Lift.InClass` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.GalRep` and `GRHReadable.New.GaloisRep.PadicPlaceEmbedding` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.CoeffRing.normLength` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Lift.dualDefect` and `GRHReadable.New.Lift.GalLattice.tateDual` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.Selmer.IsLatticeIn` (definitions bundle `GRHReadableT098` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Selmer.AbsGal` and `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.SummandCoordIndex`, `GRHReadable.New.Selmer.instDecidableEqSummandCoordIndex`, `GRHReadable.New.Selmer.instFintypeSummandCoordIndex`, `GRHReadable.New.Selmer.localChart` and `GRHReadable.New.Selmer.summandRep` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Selmer.IsLiftSetting`, `GRHReadable.New.Selmer.IsMainSummandLike`, `GRHReadable.New.Selmer.IsRepOfType`, `GRHReadable.New.Selmer.localDefectBound`, `GRHReadable.New.Selmer.localLattice` and `GRHReadable.New.Selmer.scaledTypePoly` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_isCommonRibetElement_ellVal_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

variable [PadicIso ℓ]

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.GaloisRep in
lemma eventually_exists_inClass_sum_dualDefect_le {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ)
    {J J' : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E r}
    {ρ : Y → GalRep ℓ D.E n} (h_summand : IsMainSummandLike D t J R)
    (h_type : ∀ x : Y,
      IsRepOfType V t J' (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S (ρ x))
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (π : Y) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∀ (T T₀ : AbsGal D →* Matrix r r O)
      (u : Y → AbsGal D →* Matrix n n O),
      (∀ g : AbsGal D,
        u π g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦ summandRep T i g)) →
      (∀ x : Y, IsLatticeIn (ρ x) (u x)) → IsLatticeIn R T₀ →
      (∀ v ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver v), T g = T₀ g) →
      ∃ (F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val)))
        (C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop)
        (U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ),
        (∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v)) ∧
        (∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
          InClass (F v) (C v) (U v) (localLattice (summandRep T i) v)) ∧
        ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
          (dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
          card r * localDefectBound D ℓ := by
  sorry

end RibetElement

end New.Selmer
end GRHReadable
end
