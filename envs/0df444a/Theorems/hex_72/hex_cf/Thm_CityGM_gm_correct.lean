-- Prove2me | Theorems.hex_72.hex_cf.Thm_CityGM_gm_correct
-- name    : CityGM.gm_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:51.441915+00:00
-- url     : https://prove2.me/theorems/72cf0ee2-d50b-58f3-98ed-bfc3f60e8d22
-- title:
--   Correctness of Goldwasser–Micali encryption
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes and let $x \in \mathcal{PQR}_N$ be a pseudo-square (the public key). For every bit $b$ and unit $r$, the ciphertext $c = x^b r^2$ decrypts correctly: $\mathsf{Dec}(c) := [\,c^{(p-1)/2} \not\equiv 1 \pmod p\,] = b$.
-- source:
--   Goldwasser–Micali, "Probabilistic encryption", JCSS 28(2), 1984, https://doi.org/10.1016/0022-0000(84)90070-9 §6; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem gm_correct (k : Key) (x : (ZMod k.N)ˣ) (hx : x ∈ pqrSet k) (b : Bool)
    (r : (ZMod k.N)ˣ) : gmDec k (gmEncBit x b r) = b := by sorry
end CityGM
