-- Prove2me | Theorems.hex_77.hex_e4.Thm_MuirheadMST_wishart_inv_projection
-- name    : MuirheadMST.wishart_inv_projection
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T13:05:25.08233+00:00
-- url     : https://prove2.me/theorems/77e45f2d-7dca-58f5-ac2a-00411c3c7849
-- title:
--   Theorem 3.2.11: $(CA^{-1}C^{\mathsf T})^{-1}\sim W_k\big(n-m+k,(C\Sigma^{-1}C^{\mathsf T})^{-1}\big)$
-- statement:
--   Let $A\sim W_m(n,\Sigma)$ with $n\ge m$ and $\Sigma$ positive definite, and let $C$ be a $k\times m$ matrix of rank $k$. Then
--   $$\big(CA^{-1}C^{\mathsf T}\big)^{-1}\sim W_k\Big(n-m+k,\ \big(C\Sigma^{-1}C^{\mathsf T}\big)^{-1}\Big).$$
--   Inverting a Wishart matrix, projecting onto $k$ directions and inverting again gives a Wishart matrix with $m-k$ fewer degrees of freedom. Special cases include the law $1/(A^{-1})_{ii}\sim\chi^2_{n-m+1}$ for $\Sigma=I_m$ and the chi-square law of $a^{\mathsf T}\Sigma^{-1}a/a^{\mathsf T}A^{-1}a$ (Muirhead, Theorem 3.2.12).
--
--   **Formalization Note** Matrix inverses are Mathlib's `⁻¹` (zero for a singular matrix); for $n\ge m$ the matrices inverted are invertible almost surely.
-- source:
--   R. J. Muirhead, Aspects of Multivariate Statistical Theory, Wiley, 1982 (reprinted 2005, same pagination), https://doi.org/10.1002/9780470316559, §3.2.3 'Some Properties of the Wishart Distribution', pp. 91-99 (exact page within the section unconfirmed), Theorem 3.2.11

import Mathlib
import Definitions.hex_de.hex_8e.Def_MuirheadMST_Wishart
import Definitions.hex_77.hex_91.Def_MuirheadMST_WishartBlocks

open MeasureTheory ProbabilityTheory

namespace MuirheadMST

theorem wishart_inv_projection (m n k : ℕ) (hmn : m ≤ n) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) (C : Matrix (Fin k) (Fin m) ℝ) (hC : C.rank = k) :
    (wishart m n S).map (fun A => Matrix.of.symm ((C * (Matrix.of A)⁻¹ * C.transpose)⁻¹)) =
      wishart k (n - m + k) (C * S⁻¹ * C.transpose)⁻¹ := by sorry

end MuirheadMST
