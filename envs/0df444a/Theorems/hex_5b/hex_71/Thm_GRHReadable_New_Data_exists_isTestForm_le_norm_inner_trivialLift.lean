-- Prove2me | Theorems.hex_5b.hex_71.Thm_GRHReadable_New_Data_exists_isTestForm_le_norm_inner_trivialLift
-- name    : GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:02:34.676124+00:00
-- url     : https://prove2.me/theorems/5b71850d-4795-59bf-a9af-03540870fbaa
-- title:
--   GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.AutChar.GRHReadable.New.Data.CriticalPair.GRHReadable.New.Exchange.GRHReadable.New.LValueData.GRHReadable.New.Rows.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar`):
--
--   ```lean
--   theorem exists_isTestForm_le_norm_inner_trivialLift {j : D.LiftIndex} {p q₂ : D.CriticalPair}
--       (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) :
--       ∃ c₀ : ℂ, c₀ ≠ 0 ∧
--         (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
--         ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l] (ϑ : D.Twist), l.Coprime ϑ.normQ →
--           ∃ Ξ : (lValueData hp.hasLiftRank ϑ).descentPair.FormV,
--             (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l Ξ ∧
--             ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * (l : ℝ) ^ (-D.localPrimeSumTotal l) ≤
--               ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ))‖
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.PadicPlace` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.k` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.Data.b`, `GRHReadable.New.Data.f`, `GRHReadable.New.Data.x`, `GRHReadable.New.LValueData.descentPair`, `GRHReadable.New.Data.CriticalPair.lValueData`, `GRHReadable.New.Data.CriticalPair.trivialLift` and `GRHReadable.New.Data.TameChar.normQ` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.IsTestForm` and `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.RankOneIndex`, `GRHReadable.New.Data.CriticalPair.HasEmptyRow`, `GRHReadable.New.Data.CriticalPair.IsMainPair` and `GRHReadable.New.Data.CriticalPair.ratio` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.localPrimeSumTotal` (definitions bundle `GRHReadableT160` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Data_heightLe_inv_heckeValueProd_div` and `GRHReadable.New.Data.heightLe_inv_ratio` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_2a.hex_51.Def_GRHReadableT160

section

attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data.CriticalPair end GRHReadable.New.Data.CriticalPair
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar

variable {P : Parameters} {D : Data P}

theorem exists_isTestForm_le_norm_inner_trivialLift {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l] (ϑ : D.Twist), l.Coprime ϑ.normQ →
        ∃ Ξ : (lValueData hp.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * (l : ℝ) ^ (-D.localPrimeSumTotal l) ≤
            ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ))‖ := by
  sorry

end New.Data

end
end GRHReadable
end
