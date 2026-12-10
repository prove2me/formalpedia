-- Prove2me | Theorems.hex_49.hex_fa.Thm_GRHReadable_New_Data_heightLe_chainDeterminant_one_div
-- name    : GRHReadable.New.Data.heightLe_chainDeterminant_one_div
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:13:41.159822+00:00
-- url     : https://prove2.me/theorems/49fa85ab-32ef-5de6-ba61-b06d3c2dff63
-- title:
--   GRHReadable.New.Data.heightLe_chainDeterminant_one_div: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap`):
--
--   ```lean
--   lemma heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
--       (h_single : ∀ j ∈ Icc 1 D.m,
--         HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
--           fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
--       HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount))
--         fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.PrimePadicIso` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.HeightLe` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.a` and `GRHReadable.New.Data.k` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.b` and `GRHReadable.New.Data.f` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.MFoldTwist` and `GRHReadable.New.Data.instOneMFoldTwist` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.directionAmount` (definitions bundle `GRHReadableT162` of this split); `GRHReadable.New.Data.HasSmallRatios` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.liftDeterminant` and `GRHReadable.New.Data.mainAmount` (definitions bundle `GRHReadableT175` of this split); `GRHReadable.New.Data.chainDeterminant` (definitions bundle `GRHReadableT180` of this split); `GRHReadable.New.Data.targetDim` (definitions bundle `GRHReadableT182` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.integral_forms_long` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_29.Def_GRHReadableT175
import Definitions.hex_3b.hex_d7.Def_GRHReadableT180
import Definitions.hex_a3.hex_96.Def_GRHReadableT182

section

attribute [-instance] _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap

variable {P : Parameters} {D : Data P}

lemma heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  sorry

end New.Data
end GRHReadable
end
