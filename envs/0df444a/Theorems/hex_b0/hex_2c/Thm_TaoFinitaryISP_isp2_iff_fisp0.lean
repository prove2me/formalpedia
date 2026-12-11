-- Prove2me | Theorems.hex_b0.hex_2c.Thm_TaoFinitaryISP_isp2_iff_fisp0
-- name    : TaoFinitaryISP.isp2_iff_fisp0
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:10:27.703727+00:00
-- url     : https://prove2.me/theorems/b02c7028-946c-5bf2-8b2f-78267ffdf7f6
-- title:
--   Conjecture 7: ISP2 $\iff$ FISP0
-- statement:
--   ISP2 is equivalent to the finitary statement FISP0 (see the mission description for both).
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 7 (FISP0) and the proofs of ISP2 from FISP0 and FISP0 from ISP2

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem isp2_iff_fisp0 : ISP2 ↔ FISP0 := by sorry

end TaoFinitaryISP
