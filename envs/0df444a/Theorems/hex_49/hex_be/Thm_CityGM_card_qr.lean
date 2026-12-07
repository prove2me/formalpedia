-- Prove2me | Theorems.hex_49.hex_be.Thm_CityGM_card_qr
-- name    : CityGM.card_qr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:56.936513+00:00
-- url     : https://prove2.me/theorems/49bea2ec-371e-50ac-862d-d46e35d35e6d
-- title:
--   $|\mathcal{QR}_N| = \varphi(N)/4$, $|\mathcal J_N| = \varphi(N)/2$
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes, $\mathcal{QR}_N$ the squares in $(\mathbb Z/N)^\times$, $\mathcal J_N$ the units with Jacobi symbol $\left(\frac{u}{N}\right) = 1$, and $\mathcal{PQR}_N = \mathcal J_N \setminus \mathcal{QR}_N$ the pseudo-squares. Then $4|\mathcal{QR}_N| = \varphi(N)$, $2|\mathcal J_N| = \varphi(N)$ and $4|\mathcal{PQR}_N| = \varphi(N)$.
-- source:
--   Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem card_qr (k : Key) :
    4 * (qrSet k).card = Nat.totient k.N ∧ 2 * (jSet k).card = Nat.totient k.N ∧
      4 * (pqrSet k).card = Nat.totient k.N := by sorry
end CityGM
