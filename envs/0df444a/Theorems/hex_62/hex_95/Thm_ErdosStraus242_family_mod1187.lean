-- Prove2me | Theorems.hex_62.hex_95.Thm_ErdosStraus242_family_mod1187
-- name    : ErdosStraus242.family_mod1187
-- status  : Proved
-- author  : @moona3k
-- created : 2026-10-04T23:42:13.964354+00:00
-- url     : https://prove2.me/theorems/62953e67-33f6-4279-a324-2290f1b6b39d
-- title:
--   Seven Erdős–Straus congruence families modulo 1187
-- statement:
--   For every integer $n>2$ with $n\bmod 1187\in\{1183, 1175, 1151, 1143, 1079, 1055, 791\}$ there are natural numbers $1\le x<y<z$ with $4/n=1/x+1/y+1/z$ in $\mathbb Q$. The 7 classes are the $(a,c,d)=(1,\alpha/g,g)$ specializations of the Bloom–Elsholtz parametrization at modulus $4\alpha-1=1187$, where $\alpha=297$ and $g$ runs over the divisors $\{1, 3, 9, 11, 27, 33, 99\}$ of $297$; a class is $n\equiv -4g\pmod{1187}$. The modulus is coprime to $840$ and was unsieved in the mission frontier; each class contains hard-core primes surviving all existing sieves. The statement keeps the mission's strict distinct-denominator convention.
-- source:
--   Bloom–Elsholtz, Theorem 1, pp. 239–240, https://www.math.tugraz.at/~elsholtz/WWW/papers/bloom-elsholtz-naw5-2022-23-4-237.pdf; cf. Erdős Problem 242, https://www.erdosproblems.com/242. Classes at modulus $1187=4\cdot297-1$ from the triples $(a,c,d)=(1,\alpha/g,g)$, $g\mid297$, $g<297$.

import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Insert

namespace ErdosStraus242
theorem family_mod1187 (n : ℕ) (hn : 2 < n)
    (hmod : n % 1187 ∈ ({1183, 1175, 1151, 1143, 1079, 1055, 791} : Finset ℕ)) :
    IsErdosStraus n := by sorry
end ErdosStraus242
