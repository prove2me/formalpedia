-- Prove2me | Theorems.hex_86.hex_e5.Thm_GRHReadable_New_Selmer_sum_padicValNat_mul_log_le
-- name    : GRHReadable.New.Selmer.sum_padicValNat_mul_log_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-09T21:42:26.629059+00:00
-- url     : https://prove2.me/theorems/86e58e44-b1e1-53d1-b8f5-c80abc608616
-- title:
--   GRHReadable.New.Selmer.sum_padicValNat_mul_log_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.GRHReadable.New.Selmer.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.Polynomial _root_.Multiset _root_.Finset _root_.Real`):
--
--   ```lean
--   lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) {a b : ℕ}
--       (hab : a ≤ b) : ∑ l ∈ T, (padicValNat l a : ℝ) * log l ≤ log b
--   ```
--
--   **Used by.** The proofs of `GRHReadable.New.Selmer.isNegligible_denominatorError` and `GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000

section

namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.Polynomial _root_.Multiset _root_.Finset _root_.Real

lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ l ∈ T, (padicValNat l a : ℝ) * log l ≤ log b := by
  sorry
end GRHReadable
end
