-- Prove2me | Theorems.hex_64.hex_ce.Thm_DiazModulus_finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq
-- name    : DiazModulus.finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:36.887197+00:00
-- url     : https://prove2.me/theorems/64ce64d8-cf8d-581c-b0bc-d581a74be199
-- title:
--   Theorem D, Step 3: if w·P_{2m−ρ} ⊆ F², deg w = ρ ≤ 2m and S is the image of F/f₀ in k[X]/(w), then dim S² + (2m − ρ + 1) = dim F²
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $m, \rho \ge 0$ with $\rho \le 2m$, $F \subseteq P_m$ a subspace, $w$ of degree exactly $\rho$ and $f_0$ coprime to $w$, with $wz \in F^2$ for every $z \in P_{2m-\rho}$. Let $S = \{s \in A : s \bar f_0 = \bar f \text{ for some } f \in F\}$. Then $\dim S^2 + (2m - \rho + 1) = \dim F^2$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (S² is the image of F², so dim S² = dim F² − (2m − ρ + 1)). Rank–nullity. Proved from DiazModulus.sq_le_degreeLT_of_le_degreeLT. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 3, second bullet: if `w·P_{2m−ρ} ⊆ F²` then `dim S² = dim F² − (2m − ρ + 1)`. -/
theorem finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hρm : ρ ≤ 2 * m) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀) :
    Module.finrank k ↥(S * S) + (2 * m + 1 - ρ) = Module.finrank k ↥(F * F) := by
  sorry

end DiazModulus
