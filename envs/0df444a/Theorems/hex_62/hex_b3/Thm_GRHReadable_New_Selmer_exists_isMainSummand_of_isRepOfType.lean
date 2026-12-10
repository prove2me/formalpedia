-- Prove2me | Theorems.hex_62.hex_b3.Thm_GRHReadable_New_Selmer_exists_isMainSummand_of_isRepOfType
-- name    : GRHReadable.New.Selmer.exists_isMainSummand_of_isRepOfType
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:02.298231+00:00
-- url     : https://prove2.me/theorems/62b382a1-6d57-5373-8420-8f558433f4fe
-- title:
--   GRHReadable.New.Selmer.exists_isMainSummand_of_isRepOfType: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.AutChar.GRHReadable.New.Data.GRHReadable.New.GaloisRep.GRHReadable.New.SiegelWeil.GRHReadable.New.Space.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Filter _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AutChar _root_.LinearMap _root_.GRHReadable.New.Space _root_.Subtype _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.Finset _root_.Finset`):
--
--   ```lean
--   lemma exists_isMainSummand_of_isRepOfType (ι : PadicIso ℓ) [DecidableEq n]
--       {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
--       (hO : IsLiftSetting O c 1) (b : FinPlace D.E → ℕ → ℂ) (J : (D.E →+* ℂ) → Multiset ℤ)
--       (R : GalRep ℓ D.E r) (hR : IsRepOfType O (Fintype.card r) J c ∅ R)
--       (h_trace : ∀ g : Gal(Ω/D.E), Tendsto (fun x : FrobeniusDatum D.E ↦ ι.ιℓ (b x.place 1))
--         (mostFrobeniiAt D.E g) (nhds (R g).val.trace))
--       (hJ : IsMainSummandWeights D (Fintype.card r) O.rankDiff fun σ : D.E →+* ℂ ↦
--         (J σ).map fun u : ℤ ↦ u - ((Fintype.card r - O.rankDiff) / 2 -
--           cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
--       ∃ T : GalRep ℓ D.E r, IsMainSummand O b T
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.ResField` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.FrobeniusDatum` (definitions bundle `GRHReadableT062` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.mostFrobeniiAt` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.Twist` and `GRHReadable.New.Data.instOneTwist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.rankDiff` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Selmer.cmSign` (definitions bundle `GRHReadableT147` of this split); `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.IsMainSummandWeights` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Selmer.IsLiftSetting` and `GRHReadable.New.Selmer.IsRepOfType` (definitions bundle `GRHReadableT176` of this split); `GRHReadable.New.Selmer.IsMainSummand` (definitions bundle `GRHReadableT185` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Selmer.exists_isMainSummand_descentPair` and `GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

section RowsExist

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Filter _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AutChar _root_.LinearMap _root_.GRHReadable.New.Space _root_.Subtype _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.Finset _root_.Finset

variable {P : Parameters} {D : Data P}

section DescentPair

variable {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] {O : DescentPair D.E r n} {ℓ : ℕ}
  [ThePrime ℓ]

lemma exists_isMainSummand_of_isRepOfType (ι : PadicIso ℓ) [DecidableEq n]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (hO : IsLiftSetting O c 1) (b : FinPlace D.E → ℕ → ℂ) (J : (D.E →+* ℂ) → Multiset ℤ)
    (R : GalRep ℓ D.E r) (hR : IsRepOfType O (Fintype.card r) J c ∅ R)
    (h_trace : ∀ g : Gal(Ω/D.E), Tendsto (fun x : FrobeniusDatum D.E ↦ ι.ιℓ (b x.place 1))
      (mostFrobeniiAt D.E g) (nhds (R g).val.trace))
    (hJ : IsMainSummandWeights D (Fintype.card r) O.rankDiff fun σ : D.E →+* ℂ ↦
      (J σ).map fun u : ℤ ↦ u - ((Fintype.card r - O.rankDiff) / 2 -
        cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    ∃ T : GalRep ℓ D.E r, IsMainSummand O b T := by
  sorry

end DescentPair

end RowsExist

end New.Selmer
end GRHReadable
end
