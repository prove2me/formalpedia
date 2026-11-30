-- Prove2me | Theorems.hex_c3.hex_ca.Thm_Eden_isGreatest_exteriorGrowthRate_unit
-- name    : Eden.isGreatest_exteriorGrowthRate_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:42:28.583059+00:00
-- url     : https://prove2.me/theorems/c3cab768-ff94-4d65-8d23-148dcc241de5
-- title:
--   Eden: is Greatest exterior Growth Rate unit
-- statement:
--   The largest growth rate over unit k-vectors is precisely the sum of
--   the first k ordered Lyapunov exponents, and is attained.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorMaximalGrowth.lean#L111-L121
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorMaximalGrowth.lean#L111-L121

import Definitions.hex_59.hex_1e.Def_Eden_ExteriorLimits
import Definitions.hex_63.hex_92.Def_Eden_SelectedSums
import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Mathlib.Topology.Order.LiminfLimsup
import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
set_option autoImplicit true
noncomputable section
open Filter Set
open scoped Topology
open Eden

theorem Eden.isGreatest_exteriorGrowthRate_unit {k : ℕ} (hk : k ≤ 5) (c : ℝ) (p : PhaseSpace) :
    IsGreatest (exteriorGrowthRate k c p '' {v : ExteriorSpace k | ‖v‖ = 1})
      (spectrumPartialSum (lyapunovExponent c p) k) := by sorry
