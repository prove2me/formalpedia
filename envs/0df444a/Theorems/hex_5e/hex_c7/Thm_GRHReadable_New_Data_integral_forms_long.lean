-- Prove2me | Theorems.hex_5e.hex_c7.Thm_GRHReadable_New_Data_integral_forms_long
-- name    : GRHReadable.New.Data.integral_forms_long
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:28.729585+00:00
-- url     : https://prove2.me/theorems/5ec79b1f-42d9-54aa-8da7-0f19f618ff0a
-- title:
--   GRHReadable.New.Data.integral_forms_long: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap`):
--
--   ```lean
--   theorem integral_forms_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
--       (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
--       (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
--       D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.a` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.b`, `GRHReadable.New.Data.f`, `GRHReadable.New.Data.paramW` and `GRHReadable.New.Data.principalForms` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.TwistedLattice.CovolumeLe` (definitions bundle `GRHReadableT157` of this split); `GRHReadable.New.Data.MFoldTwist`, `GRHReadable.New.Data.instOneMFoldTwist`, `GRHReadable.New.Data.signsY` and `GRHReadable.New.Data.spaceY` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.TwistedLattice.IndexLe` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Data.targetForms` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.mainAmount` (definitions bundle `GRHReadableT175` of this split); `GRHReadable.New.Data.targetDim` (definitions bundle `GRHReadableT182` of this split); `GRHReadable.New.Data.targetLattice` (definitions bundle `GRHReadableT184` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.primeRemainder_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_a3.hex_96.Def_GRHReadableT182
import Definitions.hex_68.hex_58.Def_GRHReadableT184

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

theorem integral_forms_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  sorry

end New.Data
end GRHReadable
end
