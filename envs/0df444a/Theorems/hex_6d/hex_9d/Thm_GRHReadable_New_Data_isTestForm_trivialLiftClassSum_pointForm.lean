-- Prove2me | Theorems.hex_6d.hex_9d.Thm_GRHReadable_New_Data_isTestForm_trivialLiftClassSum_pointForm
-- name    : GRHReadable.New.Data.isTestForm_trivialLiftClassSum_pointForm
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:10:52.890111+00:00
-- url     : https://prove2.me/theorems/6d9daf0e-780f-504c-9bd7-1cf678b1c5db
-- title:
--   GRHReadable.New.Data.isTestForm_trivialLiftClassSum_pointForm: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.Nat.GRHReadable.New.AutChar.GRHReadable.New.Data.CriticalPair.GRHReadable.New.Exchange.GRHReadable.New.LValueData.GRHReadable.New.LevelPlaces.GRHReadable.New.Rows.GRHReadable.New.Selmer.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar`, `open _root_.MvPolynomial _root_.Ideal.Quotient _root_.GRHReadable.New.Selmer _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.LevelPlaces in`):
--
--   ```lean
--   theorem isTestForm_trivialLiftClassSum_pointForm {l : ℕ} [Fact l.Prime]
--       (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist)
--       (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
--       {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
--       (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex p.z) R},
--         (∀ (τ : D.Φ) (a : Fin 12) (b : RankOneIndex p.z),
--           (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
--         weylRep (lValueData hp.hasLiftRank ϑ).descentPair.columnCount
--           (lValueData hp.hasLiftRank ϑ).descentPair.detExp
--           g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
--       (h₂ h₃ : Gf D.E (Fin 4)) :
--       (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l
--         (trivialLiftClassSum hq .one fun h₁ : Gf D.E (Fin (2 * p.z - 20)) ↦
--           pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
--             (testColumn_injective hq hp ϑ x₀) (twistRow p.z) ((↑) ∘ c))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Gf`, `GRHReadable.New.U`, `GRHReadable.New.instStarRing𝔸f` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.BasisTableau`, `GRHReadable.New.WeylIndexFamily`, `GRHReadable.New.instDecidableEqInfinitePlace_solutions` and `GRHReadable.New.rankAt` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.U.blockSumOne` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.weylRep` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.Modulus.ResidueRing` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.levelModulus` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.LValueData.descentPair`, `GRHReadable.New.LValueData`, `GRHReadable.New.Data.CriticalPair.lValueData` and `GRHReadable.New.Data.TameChar.one` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.IsTestForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.RankOneIndex`, `GRHReadable.New.Data.CriticalPair.HasEmptyRow`, `GRHReadable.New.Data.CriticalPair.IsMainPair` and `GRHReadable.New.Data.CriticalPair.trivialLiftClassSum` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.testColumn`, `GRHReadable.New.Data.testColumn_injective` and `GRHReadable.New.Data.twistRow` (definitions bundle `GRHReadableT175` of this split); `GRHReadable.New.Rows.pointForm` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_isTestForm_inner_kernelForm_eq` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_29.Def_GRHReadableT175
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data.CriticalPair end GRHReadable.New.Data.CriticalPair
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar

variable {P : Parameters} {D : Data P}

section Seesaw

variable {p q q₂ q₃ : D.CriticalPair}

seal Finset.sum Finset.prod Finset.univ in
open _root_.MvPolynomial _root_.Ideal.Quotient _root_.GRHReadable.New.Selmer _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.LevelPlaces in
theorem isTestForm_trivialLiftClassSum_pointForm {l : ℕ} [Fact l.Prime]
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex p.z) R},
      (∀ (τ : D.Φ) (a : Fin 12) (b : RankOneIndex p.z),
        (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
      weylRep (lValueData hp.hasLiftRank ϑ).descentPair.columnCount
        (lValueData hp.hasLiftRank ϑ).descentPair.detExp
        g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
    (h₂ h₃ : Gf D.E (Fin 4)) :
    (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l
      (trivialLiftClassSum hq .one fun h₁ : Gf D.E (Fin (2 * p.z - 20)) ↦
        pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
          (testColumn_injective hq hp ϑ x₀) (twistRow p.z) ((↑) ∘ c)) := by
  sorry

end Seesaw

end New.Data

end
end GRHReadable
end
