-- Prove2me | Theorems.hex_4b.hex_1d.Thm_CryptologyCity_kr00_tcol_bijective
-- name    : CryptologyCity.kr00_tcol_bijective
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T20:52:29.04688+00:00
-- url     : https://prove2.me/theorems/4b1dcfa3-c94f-5941-8082-ac3dcf1e8d0d
-- title:
--   KR00: $r \mapsto \mathrm{TCol}(x, m, r, m')$ is a bijection of $\mathbb Z_p$
-- statement:
--   For every $p$ and all $x, m, m' \in \mathbb Z_p$, the map $r \mapsto \mathrm{TCol}(x, m, r, m') = r + (m - m')x^{-1}$ is a bijection of $\mathbb Z_p$. So $\mathrm{TCol}$ sends a uniform $r$ to a uniform $r'$.
-- source:
--   Cryptology City, Chameleon hash function, Correctness, https://cryptology.city/Primitives/chameleon-hash-function#correctness ('TCol(td, m, ·, m') is a bijection of R' for both constructions).

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem kr00_tcol_bijective (p : ℕ) (x m m' : ZMod p) :
    Function.Bijective fun r => kr00TCol x m r m' := by sorry

end CryptologyCity
