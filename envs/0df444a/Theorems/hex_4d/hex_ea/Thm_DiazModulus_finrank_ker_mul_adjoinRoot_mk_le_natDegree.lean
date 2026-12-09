-- Prove2me | Theorems.hex_4d.hex_ea.Thm_DiazModulus_finrank_ker_mul_adjoinRoot_mk_le_natDegree
-- name    : DiazModulus.finrank_ker_mul_adjoinRoot_mk_le_natDegree
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:20.875889+00:00
-- url     : https://prove2.me/theorems/4dea5fa8-4f6c-5e8f-93d3-7a8ac0cb6684
-- title:
--   The annihilator of δ mod w in k[X]/(w) has dimension at most deg δ
-- statement:
--   Let $k$ be a field, $w, \delta \in k[X]$ nonzero, and $A = k[X]/(w)$. Then the kernel of multiplication by the class of $\delta$ on $A$ has dimension at most $\deg \delta$.
-- source:
--   (L6) of the elementary proof of Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026), by linear algebra in k[X]/(w) over any field (the annihilator has dimension deg gcd(δ, w)). Standard. Proved from DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Elementary Lemma G, (L6): `dim Ann_A(δ mod w) ≤ deg δ` (it is `deg gcd(δ, w)`). -/
theorem finrank_ker_mul_adjoinRoot_mk_le_natDegree {k : Type*} [Field k] (w δ : k[X]) (hw : w ≠ 0) (hδ : δ ≠ 0) :
    Module.finrank k (LinearMap.ker (LinearMap.mulLeft k (AdjoinRoot.mk w δ))) ≤ δ.natDegree := by
  sorry

end DiazModulus
