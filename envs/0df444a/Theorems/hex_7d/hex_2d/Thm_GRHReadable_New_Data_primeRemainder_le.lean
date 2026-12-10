-- Prove2me | Theorems.hex_7d.hex_2d.Thm_GRHReadable_New_Data_primeRemainder_le
-- name    : GRHReadable.New.Data.primeRemainder_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:56:12.049226+00:00
-- url     : https://prove2.me/theorems/7d2dfcfa-1f1e-5417-983f-eb0e9d9a682c
-- title:
--   GRHReadable.New.Data.primeRemainder_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New`, with `open GRHReadable`, `open _root_.DirichletCharacter _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ZMod`):
--
--   ```lean
--   lemma Data.primeRemainder_le {P : Parameters} (D : Data P) :
--       primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
--         |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁|
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.PrimeSevenModEight` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Parameters`, `GRHReadable.New.Parameters.instNeZeroNatQ₀` and `GRHReadable.New.Parameters.instPrimeSevenModEight` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.primeRemainder` (definitions bundle `GRHReadableT021` of this split); `GRHReadable.New.Data` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.x` and `GRHReadable.New.Data.x₁` (definitions bundle `GRHReadableT144` of this split).
--
--   **Used by.** The proof of `mathlib_riemannHypothesis` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144

section

namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.DirichletCharacter _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ZMod

namespace New

lemma Data.primeRemainder_le {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| := by
  sorry

end New
end GRHReadable
end
