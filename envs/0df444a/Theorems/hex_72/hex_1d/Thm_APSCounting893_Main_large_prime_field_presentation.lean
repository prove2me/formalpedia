-- Prove2me | Theorems.hex_72.hex_1d.Thm_APSCounting893_Main_large_prime_field_presentation
-- name    : APSCounting893.Main.large_prime_field_presentation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:36:03.173864+00:00
-- url     : https://prove2.me/theorems/721daf6b-97c3-58b1-bc1f-b8d9d2eead24
-- title:
--   Sufficiently large finite fields admit polynomial-length supported presentations
-- statement:
--   For every binary prime p and every natural size threshold B, there is a monic irreducible polynomial f over $\mathbb F_p$ with
--   $$
--   \deg f=\operatorname{bitlength}(B)+1,\qquad
--   \left|\mathbb F_p[z]/(f)\right|>B.
--   $$
--   In the supported power-basis presentation, its actual encoded length satisfies
--   $$
--   |\operatorname{encode}(p,f)|
--   \le(\operatorname{bitlength}(B)+3)
--      (2\operatorname{bitlength}(p)+3).
--   $$
--   Thus the large auxiliary fields needed for generic-parameter sampling have polynomial-size descriptions. This asserts existence and the precise degree and encoding bounds; it does not assert a Las Vegas construction algorithm.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13, printed p. 15 (PDF p. 17), https://arxiv.org/pdf/2602.17904: existence of a sufficiently large extension with polynomial degree and an irreducible defining polynomial. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The displayed encoding bound uses the mission’s explicit length-delimited binary presentation.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.large_prime_field_presentation (p:ℕ) (hp:p.Prime) (B:ℕ) :
    ∃ (f:Polynomial (ZMod p)) (hf:Irreducible f),f.Monic ∧
      f.natDegree=B.bits.length+1 ∧
      B<Nat.card (CoefficientPresentation.finite p hp f hf).Field ∧
      ((CoefficientPresentation.finite p hp f hf).encode).length≤
        (B.bits.length+3)*(2*p.bits.length+3) := by sorry
