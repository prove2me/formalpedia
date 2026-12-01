-- Prove2me | Theorems.hex_b1.hex_28.Thm_CityBGW_beaver_correct
-- name    : CityBGW.beaver_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:33.432911+00:00
-- url     : https://prove2.me/theorems/b12850cd-ec89-5a06-84c7-cfceda9da4bf
-- title:
--   Beaver multiplication is correct
-- statement:
--   Let $n\ge t+1$ and the points $\alpha_i$ be distinct. For all $s_a,s_b$, $c_a,c_b\in F^t$ and every triple $\tau$, there is $e\in F^t$ with $\mathrm{beaverOut}(\mathrm{share}(s_a,c_a),\mathrm{share}(s_b,c_b),\tau)=\mathrm{share}(s_as_b,e)$.

import Mathlib
import Definitions.hex_92.hex_de.Def_CityBGW

namespace CityBGW

theorem beaver_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : t + 1 ≤ n) (sa sb : F) (ca cb : Fin t → F) (τ : Triple t F) :
    ∃ e : Fin t → F, beaverOut α (share α sa ca) (share α sb cb) τ = share α (sa * sb) e := by sorry

end CityBGW
