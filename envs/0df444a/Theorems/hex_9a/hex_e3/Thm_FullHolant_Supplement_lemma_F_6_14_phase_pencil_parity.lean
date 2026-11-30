-- Prove2me | Theorems.hex_9a.hex_e3.Thm_FullHolant_Supplement_lemma_F_6_14_phase_pencil_parity
-- name    : FullHolant.Supplement.lemma_F_6_14_phase_pencil_parity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:50.963623+00:00
-- url     : https://prove2.me/theorems/9ae37c5c-e8b6-501a-b153-2f206ac71425
-- title:
--   Lemma F.6.14 (proof, arity four) — three single-parity phase contractions force the equal-bit slices onto one parity
-- statement:
--   Let $Y$ be a finite index set of residual strings, each carrying a parity $\mathrm{par}(y)\in\{\text{even},\text{odd}\}$. Let $A,B:Y\to\mathbb C$ be two slices. In the application $A(y)=\tilde f(00,y)$ and $B(y)=\tilde f(11,y)$ are the equal-bit slices of a Walsh signature $\tilde f$ at two chosen variables. For a phase $s$, the phase contraction is, up to a nonzero scalar,
--   $$h_s(y)=A(y)-s\,B(y).$$
--   Let $s_1,s_2,s_3$ be three distinct phases, and suppose that every contraction $h_{s_i}$ is supported on one parity class: either $h_{s_i}$ vanishes on all odd strings or it vanishes on all even strings (the zero contraction does both). Then the two slices are jointly supported on one parity class:
--   $$\bigl(A(y)=B(y)=0\ \text{for all odd }y\bigr)\quad\text{or}\quad\bigl(A(y)=B(y)=0\ \text{for all even }y\bigr).$$
--
--   This is the pencil step in the proof of Lemma F.6.14 at arity four, where each $K^+(s)$-contraction is zero, diagonal, or anti-diagonal and every entry is affine in $s$. Among three phases two contractions share a parity class, a zero contraction counting for either class. Every entry in the opposite class then vanishes at two distinct phases, so its affine coefficients vanish identically. Hence every equal-bit slice has one parity. Since $|\mu_N|\ge3$ for $N\ge3$, three distinct phases are always available.
--
--   **Formalization Note.** The parity is an arbitrary Boolean function on an arbitrary type $Y$, and the three phases are an injective map $\mathrm{Fin}\,3\to\mathbb C$. The argument does not use that the phases are roots of unity.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.14 ('At arity four, each K+(s)-contraction is zero, diagonal, or anti-diagonal, and every entry is affine in s. Among three phases, either two contractions vanish, annihilating the pencil, or two nonzero contractions have the same support parity, which forces the opposite entries to vanish identically. In the only remaining pattern—one zero, one diagonal, and one anti-diagonal contraction—each opposite pair acquires two roots, with the same conclusion. Hence every equal-bit slice has one parity.'), p.F-38 (PDF p.56).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_14_phase_pencil_parity {Y : Type} (par : Y → Bool) (A B : Y → ℂ) (s : Fin 3 → ℂ)
    (hs : Function.Injective s)
    (h : ∀ i, (∀ y, par y = true → A y - s i * B y = 0) ∨
      (∀ y, par y = false → A y - s i * B y = 0)) :
    (∀ y, par y = true → A y = 0 ∧ B y = 0) ∨ (∀ y, par y = false → A y = 0 ∧ B y = 0) := by sorry

end FullHolant.Supplement
