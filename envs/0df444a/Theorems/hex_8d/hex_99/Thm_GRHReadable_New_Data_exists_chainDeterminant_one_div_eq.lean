-- Prove2me | Theorems.hex_8d.hex_99.Thm_GRHReadable_New_Data_exists_chainDeterminant_one_div_eq
-- name    : GRHReadable.New.Data.exists_chainDeterminant_one_div_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:08.8251+00:00
-- url     : https://prove2.me/theorems/8d997d14-2fee-592b-9c95-0fedee0ce319
-- title:
--   GRHReadable.New.Data.exists_chainDeterminant_one_div_eq: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap`):
--
--   ```lean
--   lemma exists_chainDeterminant_one_div_eq :
--       ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
--         D.chainDeterminant 1 / D.chainDeterminant ϑ =
--           (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
--               ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
--             ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Data` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.TameChar.normQ` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.MFoldTwist` and `GRHReadable.New.Data.instOneMFoldTwist` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.liftDeterminant` and `GRHReadable.New.Data.quotientRatio` (definitions bundle `GRHReadableT175` of this split); `GRHReadable.New.Data.chainDeterminant` (definitions bundle `GRHReadableT180` of this split); `GRHReadable.New.Data.targetDim` (definitions bundle `GRHReadableT182` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.heightLe_chainDeterminant_one_div` of this split imports it.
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

variable (D) in
lemma exists_chainDeterminant_one_div_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant 1 / D.chainDeterminant ϑ =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j := by
  sorry

end New.Data
end GRHReadable
end
