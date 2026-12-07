-- Prove2me | Theorems.hex_a3.hex_31.Thm_CityGM_qr_crt
-- name    : CityGM.qr_crt
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:51.130173+00:00
-- url     : https://prove2.me/theorems/a331c3a1-366f-524a-acf2-bb9a30e7b038
-- title:
--   CRT characterisation of quadratic residues mod $pq$
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes. A unit $u \in (\mathbb Z/N)^\times$ is a square of a unit if and only if $\left(\frac{u}{p}\right) = \left(\frac{u}{q}\right) = 1$, i.e. $u$ is a quadratic residue modulo $p$ and modulo $q$.
-- source:
--   Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem qr_crt (k : Key) (u : (ZMod k.N)ˣ) :
    IsSquare u ↔ legendreSym k.p ((u : ZMod k.N).val : ℤ) = 1 ∧
      legendreSym k.q ((u : ZMod k.N).val : ℤ) = 1 := by sorry
end CityGM
