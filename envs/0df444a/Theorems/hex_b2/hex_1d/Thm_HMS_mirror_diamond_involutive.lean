-- Prove2me | Theorems.hex_b2.hex_1d.Thm_HMS_mirror_diamond_involutive
-- name    : HMS.mirror_diamond_involutive
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:43:37.396811+00:00
-- url     : https://prove2.me/theorems/b21d5d76-24b2-4018-bef5-540aae1086d3
-- title:
--   The mirror relation is symmetric: the mirror exchange applied twice is the identity on the diamond
-- statement:
--   The mirror relation is symmetric at the diamond level: applying the mirror exchange twice returns the original Hodge numbers within the diamond, i.e. for p <= n and q <= n, mirrorDiamond n (mirrorDiamond n h) p q = h p q.  Proof route: unfold both applications to h (n - (n - p)) q and rewrite n - (n - p) = p (nat_le_sub_sub).  This is the sense in which the mirror pairing is a symmetric relation between the two manifolds of a pair.
-- source:
--   Wikipedia, Homological mirror symmetry, https://en.wikipedia.org/wiki/Homological_mirror_symmetry (source of the quoted statements, reproduced verbatim in the definition file) ('Mirror symmetry translates the dimension number of the (p, q)-th differential form hp,q for the original manifold into hn-p,q of that for the counter pair manifold.')

import Mathlib
import Definitions.hex_43.hex_2e.Def_HMS

/-!
The mirror relation is symmetric at the diamond level: applying the mirror exchange
twice returns the original Hodge numbers within the diamond — "Mirror symmetry
translates the dimension number of the (p, q)-th differential form hp,q for the
original manifold into hn-p,q of that for the counter pair manifold", and translating
back recovers hp,q since n − (n − p) = p for p ≤ n.  This is the sense in which the
mirror pairing is symmetric: "M and W correspond to A- and B-model in string theory".
-/

namespace HMS

theorem mirror_diamond_involutive (n : ℕ) (h : ℕ → ℕ → ℕ) (p q : ℕ)
    (hp : p ≤ n) (hq : q ≤ n) :
    HMS.mirrorDiamond n (HMS.mirrorDiamond n h) p q = h p q := by sorry

end HMS
