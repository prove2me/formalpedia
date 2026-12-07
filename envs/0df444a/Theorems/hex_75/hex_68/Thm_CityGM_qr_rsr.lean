-- Prove2me | Theorems.hex_75.hex_68.Thm_CityGM_qr_rsr
-- name    : CityGM.qr_rsr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:55.130659+00:00
-- url     : https://prove2.me/theorems/7568dd8a-0c3b-5c9a-9bb6-31c8bb7d7798
-- title:
--   Random self-reducibility of quadratic residuosity
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes, and let $B$ be any randomized distinguisher. For every fixed $y \in \mathcal J_N$,\n$$\Pr_{r \gets (\mathbb Z/N)^\times}[B(y r^2) = 1] = \begin{cases}\Pr_{z \gets \mathcal{QR}_N}[B(z) = 1] & y \in \mathcal{QR}_N\\ \Pr_{z \gets \mathcal{PQR}_N}[B(z) = 1] & y \notin \mathcal{QR}_N.\end{cases}$$
-- source:
--   Goldwasser–Micali, "Probabilistic encryption", JCSS 28(2), 1984, https://doi.org/10.1016/0022-0000(84)90070-9; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem qr_rsr (k : Key) (B : QRDist k.N) (y : (ZMod k.N)ˣ) (hy : y ∈ jSet k) :
    prob (fun w : B.Ω × (ZMod k.N)ˣ => B.guess w.1 ((y * w.2 ^ 2 : (ZMod k.N)ˣ) : ZMod k.N) = true) =
      if y ∈ qrSet k then probQR k B else probPQR k B := by sorry
end CityGM
