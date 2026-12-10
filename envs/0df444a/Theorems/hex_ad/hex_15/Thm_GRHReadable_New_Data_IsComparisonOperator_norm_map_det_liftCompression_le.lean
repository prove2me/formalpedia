-- Prove2me | Theorems.hex_ad.hex_15.Thm_GRHReadable_New_Data_IsComparisonOperator_norm_map_det_liftCompression_le
-- name    : GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:18:32.707581+00:00
-- url     : https://prove2.me/theorems/ad157d8b-95ca-58ea-8711-2d5d68516417
-- title:
--   GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.New.DescentPair.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Rows.GRHReadable.New.Selmer.GRHReadable.New.Space.GRHReadable.New.«GL».GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.IsAlgClosed _root_.Module _root_.Matrix.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.Rows`, `open _root_.LinearMap _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Selmer _root_.IsUltrametricDist`, `open scoped _root_.ComplexOrder`):
--
--   ```lean
--   lemma IsComparisonOperator.norm_map_det_liftCompression_le {j : D.LiftIndex}
--       {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
--       (σ : ℂ ≃+* ℂ) :
--       ‖σ (liftCompression U 1).det‖ ≤
--         exp (finrank ℂ (D.goodForms (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2)))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair` and `GRHReadable.New.DescentPair.residueLevelChar` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.Data.b`, `GRHReadable.New.Data.descentPair`, `GRHReadable.New.Data.f`, `GRHReadable.New.Data.goodForms`, `GRHReadable.New.Data.instOneTwist`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.signsW` and `GRHReadable.New.Data.spaceW` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.goodLift` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.IsComparisonOperator` (definitions bundle `GRHReadableT186` of this split); `GRHReadable.New.Data.liftCompression` (definitions bundle `GRHReadableT187` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.heightLe_liftDeterminant_ratio` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_10.hex_a1.Def_GRHReadableT186
import Definitions.hex_89.hex_e5.Def_GRHReadableT187

section

attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.IsAlgClosed _root_.Module _root_.Matrix.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.Rows
open _root_.LinearMap _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Selmer _root_.IsUltrametricDist
open scoped _root_.ComplexOrder

variable {P : Parameters} {D : Data P}

section Comparison

lemma IsComparisonOperator.norm_map_det_liftCompression_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (liftCompression U 1).det‖ ≤
      exp (finrank ℂ (D.goodForms (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2))) := by
  sorry

end Comparison

end New.Data
end GRHReadable
end
