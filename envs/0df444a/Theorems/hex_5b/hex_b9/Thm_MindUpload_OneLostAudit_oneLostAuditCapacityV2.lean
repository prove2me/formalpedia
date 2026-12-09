-- Prove2me | Theorems.hex_5b.hex_b9.Thm_MindUpload_OneLostAudit_oneLostAuditCapacityV2
-- name    : MindUpload.OneLostAudit.oneLostAuditCapacityV2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:25:49.523243+00:00
-- url     : https://prove2.me/theorems/5bb9072e-e113-5e58-9138-58a1a6daeefb
-- title:
--   Exact inspection-span capacity when one interior audit report may be lost
-- statement:
--   In a simplified image-volume proofreading audit, place inspection sites along a one-dimensional integer coordinate, with reliable sites at both endpoints. The $n$ gaps have positive integer lengths, and their sum is the span $L$. An interior report may be lost; if this happens, the two gaps on either side are replaced by one gap of their combined length. A design is acceptable if every original gap is strictly less than an integer cap $C\ge2$ and every possible merged gap is at most $C$. Can such a design exist for the specified $n$ and $L$?
--
--   Prove that it exists if and only if
--   $$
--   n\le L\le \lfloor n/2\rfloor C+(n\bmod 2)(C-1).
--   $$
--   The result must realize every integer span in the given range, not just the longest span. For example, for $n=5$ and $C=5$, the maximum span is $14$, achieved by gaps $4,1,4,1,4$; the formal result also covers degenerate zero- and one-gap layouts.
--
--   This gives a deterministic spacing criterion for planning inspection despite one missing report. It does not model detection accuracy, multidimensional geometry, unreliable endpoint reports, or simultaneous losses. The public research route motivates a proofreading and acquisition audit; the integer-line model and the bound are a mathematical abstraction, not an empirical claim from that source.
-- source:
--   https://mind-upload.com/future.html

import Definitions.hex_f5.hex_73.Def_MindUpload_OneLostAudit_admissible
import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace MindUpload.OneLostAudit

theorem oneLostAuditCapacityV2 (cap n span : ℕ) (hc : 2 ≤ cap) :
    (∃ gs : List ℕ, gs.length = n ∧ gs.sum = span ∧ admissible cap gs) ↔
      n ≤ span ∧ span ≤ (n / 2) * cap + (n % 2) * (cap - 1) := by sorry

end MindUpload.OneLostAudit
