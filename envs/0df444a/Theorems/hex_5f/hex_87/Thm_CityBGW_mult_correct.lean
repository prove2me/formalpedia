-- Prove2me | Theorems.hex_5f.hex_87.Thm_CityBGW_mult_correct
-- name    : CityBGW.mult_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:33.902328+00:00
-- url     : https://prove2.me/theorems/5f878c4b-de4e-5c0e-b4ec-522ef3f90360
-- title:
--   GRR multiplication is correct
-- statement:
--   Let $n\ge2t+1$ and the points $\alpha_i$ be distinct. For all $s_a,s_b\in F$, $c_a,c_b\in F^t$ and all coins $r$, there is $e\in F^t$ with
--   $$\mathrm{out}(\mathrm{share}(s_a,c_a),\mathrm{share}(s_b,c_b),r)=\mathrm{share}(s_as_b,e).$$

import Mathlib
import Definitions.hex_92.hex_de.Def_CityBGW

namespace CityBGW

theorem mult_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : 2 * t + 1 ≤ n) (sa sb : F) (ca cb : Fin t → F) (r : Coins n t F) :
    ∃ e : Fin t → F, mulOut α (share α sa ca) (share α sb cb) r = share α (sa * sb) e := by sorry

end CityBGW
