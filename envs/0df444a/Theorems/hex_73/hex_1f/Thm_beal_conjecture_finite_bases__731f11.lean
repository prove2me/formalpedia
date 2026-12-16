-- Prove2me | Theorems.hex_73.hex_1f.Thm_beal_conjecture_finite_bases__731f11
-- name    : beal_conjecture_finite_bases
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-10T17:32:00.318482+00:00
-- url     : https://prove2.me/theorems/731f11cf-9640-5e9a-895f-04cc13376764
-- title:
--   Beal conjecture: finitely many coprime bases (weak form)
-- statement:
--   This is the weak, finitary consequence of the $abc$ conjecture for Beal's conjecture, using the $\gcd(a,b,c)=1$ formulation.
--
--   Let
--   $$
--   \mathcal{B}=\{(a,b,c)\in\mathbb{N}_{>0}^3:\ \exists\,x,y,z\ge 3,\ a^x+b^y=c^z\ \text{ and }\ \gcd(\gcd(a,b),c)=1\}.
--   $$
--   Then $\mathcal{B}$ is a finite set.
--
--   This is the strongest finiteness statement that the $abc$ conjecture alone yields for Beal's conjecture. The full Beal conjecture asserts that $\mathcal{B}$ is *empty*; the $abc$ conjecture only confines all such coprime bases to a finite set, and the further exclusion of each element is not a consequence of $abc$. For exponents $(3,3,3)$ the governing equation $a^3+b^3=c^3$ has no positive solution by Fermat's Last Theorem for exponent $3$; for all other exponents one has $1/x+1/y+1/z<1$, and the $abc$ conjecture bounds the radical of $a^x b^y c^z$, forcing the three perfect powers $a^x,b^y,c^z$ — and hence the bases $a,b,c$ — to lie in a fixed finite set.
--
--   **Formalization Note.** The exponents are existentially quantified, so the statement concerns the set of coprime *bases*, not of sextuples; this avoids the degenerate freedom $1^x=1$ in the exponent. The coprimality is expressed as $\gcd(\gcd(a,b),c)=1$.
-- source:
--   Beal conjecture, https://en.wikipedia.org/wiki/Beal_conjecture; finiteness consequence of the abc conjecture (Darmon–Granville)

import Mathlib

theorem beal_conjecture_finite_bases :
  {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
     (∃ x y z : ℕ, 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ t.1 ^ x + t.2.1 ^ y = t.2.2 ^ z) ∧
     Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1}.Finite := by sorry
