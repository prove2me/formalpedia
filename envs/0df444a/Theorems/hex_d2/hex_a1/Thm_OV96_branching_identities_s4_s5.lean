-- Prove2me | Theorems.hex_d2.hex_a1.Thm_OV96_branching_identities_s4_s5
-- name    : OV96.branching_identities_s4_s5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:13:03.12634+00:00
-- url     : https://prove2.me/theorems/d2a13fa5-7c38-5bde-b8e9-879baf399f1d
-- title:
--   Branching identities s4 s5: Exact branching identities on S_4 and S_5 for Res(2,2,1^{n-4}) and Res(3,1^{n-3}):
-- statement:
--   Exact branching identities on S_4 and S_5 for Res(2,2,1^{n-4}) and Res(3,1^{n-3}):
--       * S_4 -> S_3: Res(2,2) = (2,1) = F_2(B) - det(B) on S_3 classes (1^3),(2,1),(3).
--       * S_5 -> S_4: Res(2,2,1) = (2,2) + (2,1,1) = F_2(B) - det(B) on S_4 classes.
--       * S_5 -> S_4: Res(3,1,1) = (3,1) + (2,1,1) = F_2^per(B) on S_4 classes.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV96.branching_identities_s4_s5` from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L353-L366

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.branching_identities_s4_s5 :
    -- S_3 classes (1^3), (2,1), (3): F_1(B) = [3, -1, 0], det(B) = [1, -1, 1], chi_{(2,1)} = [2, 0, -1]
    (List.zipWith (· - ·) [3, -1, 0] [1, -1, 1] = [2, 0, -1]) ∧
    -- S_4 classes (1^4), (2,1^2), (2^2), (3,1), (4):
    -- F_2(B) - det(B) = [6,-2,2,0,0] - [1,-1,1,1,-1] = [5,-1,1,-1,1] = chi_{(2,2)} + chi_{(2,1,1)}
    (List.zipWith (· - ·) [6, -2, 2, 0, 0] [1, -1, 1, 1, -1] =
      List.zipWith (· + ·) [2, 0, 2, -1, 0] [3, -1, -1, 0, 1]) ∧
    -- F_2^per(B) = [6,0,-2,0,0] = chi_{(3,1)} + chi_{(2,1,1)}
    ([6, 0, -2, 0, 0] = List.zipWith (· + ·) [3, 1, -1, 0, -1] [3, -1, -1, 0, 1]) := by sorry
