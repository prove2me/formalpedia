-- Prove2me | Theorems.hex_68.hex_f7.Thm_EvenSexticQuotients_affine_maps_and_fibers
-- name    : EvenSexticQuotients.affine_maps_and_fibers
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:25:05.557267+00:00
-- url     : https://prove2.me/theorems/68f78848-039b-5424-9814-b8111f7804fc
-- title:
--   Affine quotient maps and their fibers for an even sextic
-- statement:
--   Let $K$ be a field and let $d,a,b,c\in K$ with $dc\ne0$. On the affine curve $y^2=d x^6+a x^4+b x^2+c$, the map $(x,y)\mapsto(d x^2,d y)$ takes values on
--   $$Y^2=X^3+aX^2+bdX+cd^2.$$
--   On the chart $x\ne0$, the map $(x,y)\mapsto(c/x^2,cy/x^3)$ takes values on
--   $$Y^2=X^3+bX^2+caX+dc^2.$$
--   The first map has the orbits of $(x,y)\mapsto(-x,y)$ as its affine fibers. On its chart, the second map has the orbits of $(x,y)\mapsto(-x,-y)$ as its fibers.
--
--   [Bianchi and Padurariu, §2, equations (1)–(4)](https://arxiv.org/html/2212.11635#S2)
-- source:
--   Bianchi and Padurariu, Rational points on rank 2 genus 2 bielliptic curves in the LMFDB, §2, equations (1)–(4), https://arxiv.org/html/2212.11635#S2. Lean handoff P7 and P9.

import Mathlib

theorem EvenSexticQuotients.affine_maps_and_fibers {K : Type*} [Field K] (d a b c : K) (hd : d ≠ 0) (hc : c ≠ 0) :
    (∀ x y : K, y ^ 2 = d * x ^ 6 + a * x ^ 4 + b * x ^ 2 + c →
      (d * y) ^ 2 = (d * x ^ 2) ^ 3 + a * (d * x ^ 2) ^ 2 + b * d * (d * x ^ 2) + c * d ^ 2 ∧
      (x ≠ 0 → (c * y / x ^ 3) ^ 2 =
        (c / x ^ 2) ^ 3 + b * (c / x ^ 2) ^ 2 + (c * a) * (c / x ^ 2) + d * c ^ 2)) ∧
    (∀ x y x' y' : K,
      (d * x ^ 2, d * y) = (d * x' ^ 2, d * y') ↔
        (x', y') = (x, y) ∨ (x', y') = (-x, y)) ∧
    (∀ x y x' y' : K, x ≠ 0 → x' ≠ 0 →
      ((c / x ^ 2, c * y / x ^ 3) = (c / x' ^ 2, c * y' / x' ^ 3) ↔
        (x', y') = (x, y) ∨ (x', y') = (-x, -y))) := by sorry
