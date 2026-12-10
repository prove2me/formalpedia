-- Prove2me | Theorems.hex_cf.hex_cc.Thm_GRHReadable_New_Selmer_exists_eventually_hasRootChain_mostFrobeniiAt
-- name    : GRHReadable.New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:31.005877+00:00
-- url     : https://prove2.me/theorems/cfcca14f-7b58-5efd-b535-36c106fbb9ec
-- title:
--   GRHReadable.New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.OddPart.GRHReadable.New.Patching.GRHReadable.New.Patching.Isotypic.GRHReadable.New.Selmer.IsLiftSetting.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Filter _root_.GRHReadable.New.Patching _root_.GRHReadable.New.Patching.Isotypic _root_.Real _root_.LinearMap _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.GRHReadable.New.Selmer.IsLiftSetting _root_.NeZero _root_.GRHReadable.New.OddPart _root_.PadicInt _root_.Units`):
--
--   ```lean
--   lemma exists_eventually_hasRootChain_mostFrobeniiAt {P : Parameters} {D : Data P} {ℓ : ℕ}
--       [ThePrime ℓ]
--       [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
--       {O : DescentPair D.E r n} {ϑ : D.Twist} {ram : ENNReal}
--       (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
--       (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
--       (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
--         ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
--       {wt : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E r} (hR : IsMainSummandLike D O.rankDiff wt R)
--       (ν : ℕ) (g : AbsGal D) :
--       ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
--         ∀ᶠ y : FrobeniusDatum D.E in mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g),
--
--           y.place ∉ badPlaces D ℓ ∧
--           B.IsOffLevel ![] y.place ∧
--
--           (∀ x : B.Eigensystem ![], IsWeakLift O x.val →
--             ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
--             (∀ k : ℕ, ‖(normalisedRep O x.val.galRep y.frob).val.charpoly.coeff k -
--               (S * ∏ i ∈ Finset.range O.rankDiff,
--                 (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ i))).coeff k‖ < 1) →
--             ∃ e : EllAdicIntegers[X],
--               HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ))
--                 y.place.q (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
--               e.eval 1 = 1) ∧
--
--           1 ≤ ‖(ϑ.invAvatar y.frob • (R y.frob).val).charpoly.eval 1‖
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.ThePrime` and `GRHReadable.New.FinPlace.q` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.stdSpace` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.cyclotomicChar` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.FrobeniusDatum` (definitions bundle `GRHReadableT062` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Selmer.cyclotomicInv` (definitions bundle `GRHReadableT079` of this split); `GRHReadable.New.mostFrobeniiAt` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.Patching.HasRootChain` and `GRHReadable.New.Selmer.IsAuxTwist` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.columnCount` and `GRHReadable.New.DescentPair.detExp` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Patching.BaseLevel`, `GRHReadable.New.Patching.EllAdicIntegers`, `GRHReadable.New.Patching.Isotypic`, `GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex` and `GRHReadable.New.Patching.BaseLevel.Eigensystem` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.rankDiff` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Patching.BaseLevel.IsOffLevel`, `GRHReadable.New.Patching.Isotypic.galRep` and `GRHReadable.New.Patching.Isotypic.heckePolyAt` (definitions bundle `GRHReadableT156` of this split); `GRHReadable.New.Data.chosenGroupOrder`, `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.badPlaces` and `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.TameChar.invAvatar` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Selmer.IsMainSummandLike`, `GRHReadable.New.Selmer.IsWeakLift`, `GRHReadable.New.Selmer.normalisedRep` and `GRHReadable.New.Selmer.normalizingAvatar` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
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

lemma exists_eventually_hasRootChain_mostFrobeniiAt {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {wt : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E r} (hR : IsMainSummandLike D O.rankDiff wt R)
    (ν : ℕ) (g : AbsGal D) :
    ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      ∀ᶠ y : FrobeniusDatum D.E in mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g),

        y.place ∉ badPlaces D ℓ ∧
        B.IsOffLevel ![] y.place ∧

        (∀ x : B.Eigensystem ![], IsWeakLift O x.val →
          ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
          (∀ k : ℕ, ‖(normalisedRep O x.val.galRep y.frob).val.charpoly.coeff k -
            (S * ∏ i ∈ Finset.range O.rankDiff,
              (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ i))).coeff k‖ < 1) →
          ∃ e : EllAdicIntegers[X],
            HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ))
              y.place.q (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
            e.eval 1 = 1) ∧

        1 ≤ ‖(ϑ.invAvatar y.frob • (R y.frob).val).charpoly.eval 1‖ := by
  sorry

end New.Selmer
end GRHReadable
end
