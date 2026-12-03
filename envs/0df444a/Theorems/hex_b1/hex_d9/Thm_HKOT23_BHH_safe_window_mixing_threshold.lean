-- Prove2me | Theorems.hex_b1.hex_d9.Thm_HKOT23_BHH_safe_window_mixing_threshold
-- name    : HKOT23.BHH.safe_window_mixing_threshold
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:34.149903+00:00
-- url     : https://prove2.me/theorems/b1d94f6b-a66c-5b3d-872d-8ac47a24b14f
-- title:
--   Numerical mixing threshold at the safe logarithmic window
-- statement:
--   For every positive integer $r$, let $\ell=6\,\operatorname{clog}_2(2r)$. Then
--   $$\frac{7r^2}{2^\ell}\le\frac{1}{2\sqrt\ell}.$$
--
--   The coefficient $7$ combines a factor-two residual contribution and five projection-replacement errors. This verifies the numerical threshold for the repaired BHH/Nachtergaele mixing estimate.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHWindowBudget.lean`, lines 65–82 (module `Solutions.HKOT23BHHWindowBudget`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safe_window_mixing_threshold {r : ℕ} (hr : 0 < r) :
    7*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤
      1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by sorry
