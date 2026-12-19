-- Prove2me | Theorems.hex_b3.hex_26.Thm_Prove2MeZengUnscaled_unscaled_root_separation
-- name    : Prove2MeZengUnscaled.unscaled_root_separation
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:22:47.313043+00:00
-- url     : https://prove2.me/theorems/b326641b-2ff0-5c3e-bf82-44e3b912249b
-- title:
--   Strict interlacing with a uniform factor q²
-- statement:
--   For every 0 < q < 1 and θ > −1, each row of order n factors into n simple negative roots with strictly increasing positive magnitudes. Each root magnitude in row n lies strictly between the corresponding magnitude in row n+1 and q² times the following magnitude in row n+1. [Original source](https://arxiv.org/abs/2610.28691v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/zeng-unscaled-interlacing/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/zeng-unscaled-interlacing/README.md)
-- source:
--   Jiang Zeng, arXiv:2610.28691v2, equations (1.3), (9.1)–(9.2), Theorem 9.3 and concluding Question 1, https://arxiv.org/abs/2610.28691v2

import Definitions.hex_44.hex_3e.Def_Prove2MeZengUnscaled

open Prove2MeZengUnscaled

open scoped BigOperators

theorem Prove2MeZengUnscaled.unscaled_root_separation (q θ : ℝ) (hq : 0 < q) (hq' : q < 1) (hθ : -1 < θ) :
    let c := q ^ (θ+1)
    ∃ r : (n : ℕ) → Fin n → ℝ,
      (∀ n, StrictMono (r n) ∧ (∀ i, 0 < r n i) ∧ (row q c n).leadingCoeff ≠ 0 ∧
        row q c n = Polynomial.C (row q c n).leadingCoeff *
          ∏ i, (Polynomial.X + Polynomial.C (r n i))) ∧
      ∀ (n : ℕ) (i : Fin n),
        r (n+1) ⟨i.val, by omega⟩ < r n i ∧
        r n i < q^2 * r (n+1) ⟨i.val+1, by omega⟩ := by sorry
