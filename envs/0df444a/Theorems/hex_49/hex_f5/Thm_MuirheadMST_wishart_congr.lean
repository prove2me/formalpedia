-- Prove2me | Theorems.hex_49.hex_f5.Thm_MuirheadMST_wishart_congr
-- name    : MuirheadMST.wishart_congr
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T12:54:34.724236+00:00
-- url     : https://prove2.me/theorems/49f52d35-a526-4087-bdbd-abc2469ae849
-- title:
--   Theorem 3.2.5: $CAC^{\mathsf T}\sim W_k(n, C\Sigma C^{\mathsf T})$
-- statement:
--   Let $A\sim W_m(n,\Sigma)$ with $\Sigma$ positive definite, and let $C$ be a $k\times m$ matrix of rank $k$. Then
--   $$CAC^{\mathsf T}\sim W_k\big(n,\ C\Sigma C^{\mathsf T}\big).$$
--   Linear images of Wishart matrices are again Wishart, with the same degrees of freedom; this is the basic tool for changing coordinates in Wishart computations.
--
--   **Formalization Note** $W_m(n,\Sigma)$ is the law of $Z^{\mathsf T}Z$ for an $n\times m$ matrix $Z$ with independent $N_m(0,\Sigma)$ rows (definitions file `MuirheadMST_Wishart`).
-- source:
--   R. J. Muirhead, Aspects of Multivariate Statistical Theory, Wiley, 1982 (reprinted 2005, same pagination), https://doi.org/10.1002/9780470316559, §3.2.3 'Some Properties of the Wishart Distribution', pp. 91-99 (exact page within the section unconfirmed), Theorem 3.2.5

import Mathlib
import Definitions.hex_de.hex_8e.Def_MuirheadMST_Wishart
import Definitions.hex_77.hex_91.Def_MuirheadMST_WishartBlocks

open MeasureTheory ProbabilityTheory

namespace MuirheadMST

theorem wishart_congr (m n k : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (C : Matrix (Fin k) (Fin m) ℝ) (hC : C.rank = k) :
    (wishart m n S).map (fun A => Matrix.of.symm (C * Matrix.of A * C.transpose)) =
      wishart k n (C * S * C.transpose) := by sorry

end MuirheadMST
