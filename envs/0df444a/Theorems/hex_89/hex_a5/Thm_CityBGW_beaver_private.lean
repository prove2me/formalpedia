-- Prove2me | Theorems.hex_89.hex_a5.Thm_CityBGW_beaver_private
-- name    : CityBGW.beaver_private
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:34.085161+00:00
-- url     : https://prove2.me/theorems/89a52257-99f6-57ff-a785-81e070ad3e41
-- title:
--   Beaver multiplication is perfectly private
-- statement:
--   Let the points $\alpha_i$ be distinct and nonzero and $T$ a set of at most $t$ parties. If two input configurations $(s_a,c_a,s_b,c_b)$ and $(s_a',c_a',s_b',c_b')$ give the same shares to every party in $T$, then for every possible view $v$,
--   $$\Pr_\tau[\mathrm{view}_T(a,b,\tau)=v]=\Pr_\tau[\mathrm{view}_T(a',b',\tau)=v]$$
--   over a uniformly random triple $\tau$, where the view is $T$'s triple shares and both opened vectors.

import Mathlib
import Definitions.hex_92.hex_de.Def_CityBGW

namespace CityBGW

theorem beaver_private {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F)
    (ha : ∀ k ∈ T, share α sa ca k = share α sa' ca' k)
    (hb : ∀ k ∈ T, share α sb cb k = share α sb' cb' k)
    (v : (T → F × F × F) × (Fin n → F) × (Fin n → F)) :
    prob (fun τ : Triple t F => beaverView α T (share α sa ca) (share α sb cb) τ = v) =
      prob (fun τ : Triple t F => beaverView α T (share α sa' ca') (share α sb' cb') τ = v) := by sorry

end CityBGW
