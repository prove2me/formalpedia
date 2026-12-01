-- Prove2me | Theorems.hex_89.hex_58.Thm_PIRLB_index_bound
-- name    : PIRLB.index_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:54:26.360642+00:00
-- url     : https://prove2.me/theorems/8958cd12-d1dd-5e12-b233-b8fbb7f7b853
-- title:
--   Index bound for dual PIR
-- statement:
--   Let $n, t$ satisfy $100t < n$. Every $(n,1,t,0)$-dual PIR, that is, $t$ bits of advice about $D$ followed by a guess of $D[q]$ for one uniform index $q$ and no hint, satisfies
--
--   $$
--   \Pr[R = D[q]] \;<\; 0.6 .
--   $$
--
--   This is the one-way communication lower bound for the Index problem in its distributional form, with shared randomness allowed.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem index_bound (n t : ℕ) (ht : 100 * t < n) (T : DualPIR n 1 t 0) :
    T.success < 0.6 := by
  sorry

end PIRLB
