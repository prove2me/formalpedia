-- Prove2me | Theorems.hex_92.hex_8a.Thm_APSCounting893_Main_quotient_residue_from_modular_inverse
-- name    : APSCounting893.Main.quotient_residue_from_modular_inverse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:58:14.67105+00:00
-- url     : https://prove2.me/theorems/928aa610-595e-5781-87aa-7b3177366497
-- title:
--   Quotient residue from a modular inverse and remainder residues
-- statement:
--   Let $X,D,h$ be natural numbers and $p$ a prime. Suppose $Dh\equiv1\pmod p$. Then the quotient residue is determined by the dividend residue, remainder residue, and modular inverse:
--   $$
--   \left(h\left((X\bmod p)+p-((X\bmod D)\bmod p)\right)\right)\bmod p
--   =\left\lfloor\frac XD\right\rfloor\bmod p.
--   $$
--   The inner difference is nonnegative after adding $p$. Reducing it modulo $p$ before multiplication gives the same expression, as in the formal statement. The inverse hypothesis excludes divisors that vanish modulo $p$.
--
--   This is the componentwise identity used when CRT division reconstructs a quotient from the difference between a dividend and its remainder.
-- source:
--   Arithmetic identity in Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Lemma 4.5, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; used for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false

theorem APSCounting893.Main.quotient_residue_from_modular_inverse (X D p h : ℕ) (hp : p.Prime) (hinv : (D*h)%p=1) :
    (h*((X%p+p-(X%D)%p)%p))%p=(X/D)%p := by sorry
