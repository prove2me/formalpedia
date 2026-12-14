-- Prove2me | Theorems.hex_8b.hex_db.Thm_SimpleOmega94_matMulExp_le_formalOmega_square
-- name    : SimpleOmega94.matMulExp_le_formalOmega_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:49:55.482236+00:00
-- url     : https://prove2.me/theorems/8bdb4c6c-f26a-53aa-ae9a-8acae629b61c
-- title:
--   Tensor-rank exponent bounded above by formal arithmetic exponent
-- statement:
--   Let $F$ be any field. Write $\omega_{\mathrm{rank}}(F) := \inf_{n \ge 2} \frac{\log R_F(\langle n, n, n \rangle)}{\log n}$ for the bilinear tensor-rank exponent of square matrix multiplication over $F$, and write $\omega_{\mathrm{arith}}(F; 1, 1, 1)$ for the formal division-free straight-line arithmetic exponent of square matrix multiplication. Then
--
--   $$
--   \omega_{\mathrm{rank}}(F) \le \omega_{\mathrm{arith}}(F; 1, 1, 1).
--   $$
--
--   Extracting the bidegree-$(1,1)$ homogeneous component of each register in a formally correct division-free straight-line program shows that every $n \times n$ matrix multiplication program of arithmetic cost $c$ yields a bilinear tensor decomposition of rank at most $2c$.
-- source:
--   Strassen 1973 (Vermeidung von Divisionen) & Bürgisser–Clausen–Shokrollahi, Algebraic Complexity Theory, Ch. 14–15

import Definitions.hex_07.hex_5d.Def_OAI_SpectralBooks_MatrixExponent
import Definitions.hex_f6.hex_7f.Def_mme_omega

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem matMulExp_le_formalOmega_square (F : Type u) [Field F] :
    MME.matMulExp F ≤ OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 1 := by
  sorry

end SimpleOmega94
