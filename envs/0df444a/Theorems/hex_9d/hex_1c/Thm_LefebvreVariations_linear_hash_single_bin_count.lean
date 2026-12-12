-- Prove2me | Theorems.hex_9d.hex_1c.Thm_LefebvreVariations_linear_hash_single_bin_count
-- name    : LefebvreVariations.linear_hash_single_bin_count
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T01:00:57.555652+00:00
-- url     : https://prove2.me/theorems/9d1c1257-369e-5492-9352-398fe4990578
-- title:
--   Lefebvre's variations — random linear hashing over a prime field sends a fixed nonzero key to every bin equally often
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $p$ be prime, $\ell, u \ge 0$, let $R \in \mathbb{F}_p^u$ be a fixed **nonzero** key and $y \in \mathbb{F}_p^\ell$ a fixed bin. For a uniformly random linear map $\mathbb{F}_p^u \to \mathbb{F}_p^\ell$ given by an $\ell \times u$ matrix $Z$ over $\mathbb{F}_p$,
--
--   $$\#\{Z : ZR = y\} = p^{\ell(u-1)}, \qquad\text{so}\qquad \Pr[h(R)=y] = p^{-\ell}:$$
--
--   every bin is hit with exactly the same probability.
--
--   Each row of $Z$ is one affine condition on $u$ coordinates whose coefficient vector $R$ is nonzero, so each row has exactly $p^{u-1}$ solutions, and the $\ell$ rows are independent.
--
--   **Why this is a Lefebvre variation.** This is the one-key case $k=1$ of the product-moment argument used for single-bin tail bounds in random linear hashing: the baseline uniformity fact for a single fixed key, isolated as a finite counting statement.
--
--   **Formalization Note.** The count is `Nat.card` of the subtype of matrices `Z` with `Z.mulVec R = y`; uniformity per row is the fibre count of the dot-product map with $R$.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). Elementary linear algebra: each of the l rows is one affine condition on u coordinates with a nonzero coefficient vector (the uniform-bin fact behind the single-bin tail bounds for random linear hashing).

import Mathlib

namespace LefebvreVariations

/-- Random linear hashing over a prime field, the one-key case: a uniformly random linear map
`F_p^u → F_p^ℓ`, given by an `ℓ × u` matrix `Z`, sends any fixed nonzero key `R` to every bin `y`
with the same probability. Equivalently, exactly `p^{ℓ(u−1)}` of the `p^{ℓu}` matrices `Z` satisfy
`Z R = y`, so `Pr[h(R) = y] = p^{−ℓ}`. This is the uniform-bin fact behind the single-bin tail
bounds for random linear hashing (the case `k = 1` of the product-moment argument).
Source: elementary linear algebra (each of the `ℓ` rows is one affine condition on `u` coordinates
with a nonzero coefficient vector). -/
theorem linear_hash_single_bin_count (p : ℕ) [Fact p.Prime] (ℓ u : ℕ) (R : Fin u → ZMod p)
    (hR : R ≠ 0) (y : Fin ℓ → ZMod p) :
    Nat.card {Z : Matrix (Fin ℓ) (Fin u) (ZMod p) // Z.mulVec R = y} = p ^ (ℓ * (u - 1)) := by sorry

end LefebvreVariations
