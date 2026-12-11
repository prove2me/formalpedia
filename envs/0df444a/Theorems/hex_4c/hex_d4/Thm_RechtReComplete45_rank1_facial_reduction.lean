-- Prove2me | Theorems.hex_4c.hex_d4.Thm_RechtReComplete45_rank1_facial_reduction
-- name    : RechtReComplete45.rank1_facial_reduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:54:55.427075+00:00
-- url     : https://prove2.me/theorems/4cd41496-0742-5baa-91e5-317cf1e9032b
-- title:
--   Rank1 facial reduction: Rank-1 Facial Reduction Lemma (used for 4U, 5U, and X_triv of 4L_sharp):
-- statement:
--   Rank-1 Facial Reduction Lemma (used for 4U, 5U, and X_triv of 4L_sharp):
--       If a symmetric bilinear form Q satisfies Q(w, y) = 0 for all y,
--       then for any decomposition v = u + c * w we have Q(v, v) = Q(u, u).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReComplete45.rank1_facial_reduction` from `src/lean/RechtReComplete45.lean` (`ARR-2026-5YG0TT1H3V9EP97Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Co", AIRR.SCIENCE record ARR-2026-5YG0TT1H3V9EP97Z, https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/ — src/lean/RechtReComplete45.lean#L250-L269

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem RechtReComplete45.rank1_facial_reduction
    {V : Type} (Q : V → V → Int)
    (add : V → V → V) (smul : Int → V → V)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_add_l : ∀ x y z, Q (add x y) z = Q x z + Q y z)
    (h_smul_l : ∀ c x y, Q (smul c x) y = c * Q x y)
    (w : V) (h_ker : ∀ y, Q w y = 0)
    (v u : V) (c : Int) (h_decomp : v = add u (smul c w)) :
    Q v v = Q u u := by sorry
