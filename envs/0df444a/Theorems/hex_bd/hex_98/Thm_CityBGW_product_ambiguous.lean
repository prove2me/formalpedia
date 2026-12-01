-- Prove2me | Theorems.hex_bd.hex_98.Thm_CityBGW_product_ambiguous
-- name    : CityBGW.product_ambiguous
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:34.175489+00:00
-- url     : https://prove2.me/theorems/bd985bf9-c22b-56ec-8c82-cbb66e2f3571
-- title:
--   Local products do not determine the product when $n\le2t$
-- statement:
--   Let $n\le2t$ and the points $\alpha_i$ be nonzero. There are $s_a,s_b,s_a',s_b'\in F$ and $c_a,c_b,c_a',c_b'\in F^t$ with $s_as_b\ne s_a's_b'$ and, for every party $i$,
--   $$\mathrm{share}(s_a,c_a)_i\cdot\mathrm{share}(s_b,c_b)_i=\mathrm{share}(s_a',c_a')_i\cdot\mathrm{share}(s_b',c_b')_i.$$

import Mathlib
import Definitions.hex_92.hex_de.Def_CityBGW

namespace CityBGW

theorem product_ambiguous {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F)
    (h0 : ∀ i, α i ≠ 0) (hn : n ≤ 2 * t) :
    ∃ (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F),
      sa * sb ≠ sa' * sb' ∧
      ∀ i, share α sa ca i * share α sb cb i = share α sa' ca' i * share α sb' cb' i := by sorry

end CityBGW
