-- Prove2me | Theorems.hex_92.hex_f6.Thm_PIRLB_no_depir
-- name    : PIRLB.no_depir
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:54:46.843846+00:00
-- url     : https://prove2.me/theorems/92f6bc1a-672e-5cb0-90ab-d8d05481bd50
-- title:
--   No doubly efficient PIR from blackbox cryptography
-- statement:
--   There is $N$ such that for all $n \ge N$, all $t, q$ with $100 t < n$, and all $\varepsilon \ge 9/10$ and $\delta \le 1/20$, there is no scheme with a single query and no client state (parameters $(n,1,0)$) that has an oracle-free encoding, a server view fitting in $t$ bits, at most $q$ server oracle queries online, and is $\varepsilon$-correct and $\delta$-private against adversaries making at most $q$ oracle queries.
--
--   A scheme without client state is a public-key or unkeyed doubly efficient PIR, with any public key included in the encoding. So such DEPIR needs online communication plus server oracle work of at least $n/100$ bits, also in its weak-privacy form.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem no_depir : ∃ N : ℕ, ∀ n ≥ N, ∀ (t q : ℕ) (ε δ : ℝ) (P : Scheme n 1 0),
    100 * t < n → 9 / 10 ≤ ε → δ ≤ 1 / 20 →
    P.OracleFree → P.ViewBits t → P.SrvQueries q → P.Correct ε → ¬ P.Private δ q := by
  sorry

end PIRLB
