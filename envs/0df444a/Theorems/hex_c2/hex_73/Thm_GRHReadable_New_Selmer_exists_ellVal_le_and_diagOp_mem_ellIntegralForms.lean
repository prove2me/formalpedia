-- Prove2me | Theorems.hex_c2.hex_73.Thm_GRHReadable_New_Selmer_exists_ellVal_le_and_diagOp_mem_ellIntegralForms
-- name    : GRHReadable.New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:19:14.9736+00:00
-- url     : https://prove2.me/theorems/c273e9e5-1d83-5f54-b860-f95a7502de0d
-- title:
--   GRHReadable.New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.OddPart.GRHReadable.New.Patching.GRHReadable.New.Patching.Isotypic.GRHReadable.New.Selmer.IsLiftSetting.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Filter _root_.GRHReadable.New.Patching _root_.GRHReadable.New.Patching.Isotypic _root_.Real _root_.LinearMap _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.GRHReadable.New.Selmer.IsLiftSetting _root_.NeZero _root_.GRHReadable.New.OddPart _root_.PadicInt _root_.Units`):
--
--   ```lean
--   lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForms {P : Parameters} {D : Data P} {ℓ : ℕ}
--       [ThePrime ℓ]
--       [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
--       {O : DescentPair D.E r n} {ϑ : D.Twist}
--       {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
--       {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
--       {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} {sel : ENNReal}
--       {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
--       (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel x₀ x)
--       (h_sel_ne_top : sel ≠ ⊤) {wt : (D.E →+* ℂ) → Multiset ℤ}
--       (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
--       (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E),
--         (∀ k : K, u k ∉ badPlaces D ℓ) →
--         ∀ x ∈ B.Eigensystem u, IsRepOfType O O.rankDiff wt
--           (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
--           (Set.conjClosure ϑ.Q ∪ (Set.range u).conjClosure) (normalisedRep O x.galRep))
--       (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
--         ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
--           ((normalisedRep O x.galRep g).val - ϑ.invAvatar g • 1) *
--             ((normalisedRep O x.galRep g).val - 1) = 0)
--       (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) :
--       ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : B.Eigensystem L → PadicAlgCl ℓ),
--
--         (∀ x : B.Eigensystem L, x.val = x₀ →
--           ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * s x) ≤ liftValuationBound ℓ O ram sel) ∧
--
--         ∀ l ∈ B.formsOfLevel ![], D.chosenGroupOrder • l ∈ BaseLevel.ellIntegralForms →
--           ∀ y ∈ B.formsOfLevel ![],
--           (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
--             (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
--           (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
--             (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
--             B.diagOp s₁ l = B.diagOp s₁ y) →
--           D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y ∈ BaseLevel.ellIntegralForms
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.stdSpace` and `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.inertiaAbove` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.ellVal` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Selmer.IsAuxTwist` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.columnCount` and `GRHReadable.New.DescentPair.detExp` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Patching.BaseLevel`, `GRHReadable.New.Patching.EllAdicIntegers`, `GRHReadable.New.Patching.Isotypic`, `GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex`, `GRHReadable.New.Patching.BaseLevel.Eigensystem`, `GRHReadable.New.Patching.BaseLevel.diagOp` and `GRHReadable.New.Patching.BaseLevel.formsOfLevel` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.rankDiff` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Patching.BaseLevel.ellIntegralForms` and `GRHReadable.New.Patching.Isotypic.galRep` (definitions bundle `GRHReadableT156` of this split); `GRHReadable.New.Data.chosenGroupOrder`, `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.badPlaces` and `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.TameChar.invAvatar` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Selmer.IsLiftSetting`, `GRHReadable.New.Selmer.IsRepOfType`, `GRHReadable.New.Selmer.IsWeakLift`, `GRHReadable.New.Selmer.normalisedRep` and `GRHReadable.New.Selmer.scaledTypePoly` (definitions bundle `GRHReadableT176` of this split); `GRHReadable.New.Selmer.IsLiftWithTwistedLattice` and `GRHReadable.New.Selmer.liftValuationBound` (definitions bundle `GRHReadableT185` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.denominatorLe_clearingBound` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Patching.Isotypic end GRHReadable.New.Patching.Isotypic
namespace GRHReadable.New.Selmer.IsLiftSetting end GRHReadable.New.Selmer.IsLiftSetting
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Filter _root_.GRHReadable.New.Patching _root_.GRHReadable.New.Patching.Isotypic _root_.Real _root_.LinearMap _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.GRHReadable.New.Selmer.IsLiftSetting _root_.NeZero _root_.GRHReadable.New.OddPart _root_.PadicInt _root_.Units

lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForms {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} {sel : ENNReal}
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel x₀ x)
    (h_sel_ne_top : sel ≠ ⊤) {wt : (D.E →+* ℂ) → Multiset ℤ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E),
      (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, IsRepOfType O O.rankDiff wt
        (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
        (Set.conjClosure ϑ.Q ∪ (Set.range u).conjClosure) (normalisedRep O x.galRep))
    (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
        ((normalisedRep O x.galRep g).val - ϑ.invAvatar g • 1) *
          ((normalisedRep O x.galRep g).val - 1) = 0)
    (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) :
    ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : B.Eigensystem L → PadicAlgCl ℓ),

      (∀ x : B.Eigensystem L, x.val = x₀ →
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * s x) ≤ liftValuationBound ℓ O ram sel) ∧

      ∀ l ∈ B.formsOfLevel ![], D.chosenGroupOrder • l ∈ BaseLevel.ellIntegralForms →
        ∀ y ∈ B.formsOfLevel ![],
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
          B.diagOp s₁ l = B.diagOp s₁ y) →
        D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y ∈ BaseLevel.ellIntegralForms := by
  sorry

end New.Selmer
end GRHReadable
end
