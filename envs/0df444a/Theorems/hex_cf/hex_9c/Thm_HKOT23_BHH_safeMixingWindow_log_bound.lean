-- Prove2me | Theorems.hex_cf.hex_9c.Thm_HKOT23_BHH_safeMixingWindow_log_bound
-- name    : HKOT23.BHH.safeMixingWindow_log_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:26:26.416913+00:00
-- url     : https://prove2.me/theorems/cf9c2f64-debf-5ee8-83a3-0b6c19e301a2
-- title:
--   Logarithmic upper bound on the safe mixing window
-- statement:
--   For every positive integer $r$, the safe window $\ell(r)=6\,\operatorname{clog}_2(2r)$ satisfies
--   $$\ell(r)<6\bigl(\log_2(2r)+1\bigr).$$
--
--   This shows that the enlarged window used for the valid overlap bound remains logarithmic in the moment order.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHWindowBudget.lean`, lines 34–43 (module `Solutions.HKOT23BHHWindowBudget`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safeMixingWindow_log_bound {r : ℕ} (hr : 0 < r) :
    (HKOT23.BHH.safeMixingWindow r:ℝ) < 6*(Real.logb 2 (2*r)+1) := by sorry
