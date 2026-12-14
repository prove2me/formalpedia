-- Prove2me | Theorems.hex_5a.hex_3c.Thm_TCS7167HiddenWeights_recovery_bound
-- name    : TCS7167HiddenWeights.recovery_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:22:51.572482+00:00
-- url     : https://prove2.me/theorems/5a3c1ecd-518d-58e1-966f-3aed17bd5ced
-- title:
--   Planted subset recovery with hidden weights and finite side information
-- statement:
--   Choose a uniform Boolean selector $x$ of length $n$ and independent uniform weights in a finite abelian group. Fix a hidden set $H$ of coordinates before sampling. A decoder sees every weight outside $H$, the full target sum, and a hint from a finite nonempty alphabet of size $s$. The hint may depend on the entire weight vector and selector. Every decoder recovers the full selector with probability at most $2^{-|H|}+s/2^n$. The formal inequality holds for any finite hint type whenever the displayed functions are given.
-- source:
--   New finite counting lemma for the restricted observation model of this statement, motivated by the pivot-coordinate calculation of Impagliazzo–Naor, §1.1, Proposition 1.1(1), PDF pp. 4–5. The hint and hidden-coordinate bound is derived here. Impagliazzo and Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, §1.1, pp. 3–5, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf#page=4 (modular subset sum).

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
open Atlas500.B TCS7167PackedSubsetSum

theorem TCS7167HiddenWeights.recovery_bound {n : ℕ} {R L : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype L]
    (H : Finset (Fin n)) (hint : Cube n → (Fin n → R) → L)
    (decode : (Fin n → R) → R → L → Cube n) :
    frac (fun p : Cube n × (Fin n → R) =>
      decode (fun i => if i ∈ H then 0 else p.2 i)
        (value p.2 p.1) (hint p.1 p.2) = p.1) ≤
      1 / (2 : ℝ)^H.card + Fintype.card L / (2 : ℝ)^n := by sorry
