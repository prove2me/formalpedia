-- Prove2me | Theorems.hex_83.hex_85.Thm_XerothNullConeSources_ordered_pulse_contact_second_derivative
-- name    : XerothNullConeSources.ordered_pulse_contact_second_derivative
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:48:47.411314+00:00
-- url     : https://prove2.me/theorems/83852bd8-fda4-54d7-811b-0cdf729c5966
-- title:
--   Second source derivative for two ordered linear pulses and a contact pulse
-- statement:
--   Three disjoint source pulses provide a finite-time instance of the ordered second variation in Eq. (4.28). For elements $A,B,C$ of a complete real normed algebra define the source-dependent propagator by
--   $$U(j)=\exp(jB)\exp(j^2 C/2)\exp(jA).$$
--   The earliest pulse has integrated generator $jA$, the middle pulse has purely quadratic integrated generator $j^2 C/2$, and the latest pulse has integrated generator $jB$. Then
--   $$U''(0)=C+B^2+2BA+A^2.$$
--   The middle pulse supplies the contact term; the product $BA$ retains the temporal order. No commutation hypothesis is imposed. Anti-Hermitian generators give a finite-dimensional unitary example; the statement also holds in a general unital real Banach algebra. This checks the disjoint-pulse specialization of the bounded source identity. The full gravitational propagator and continuum functional determinant are outside its premises.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §4.3 Eq. (4.28) and Appendix C.2. Three separated, bounded source pulses, zero reference generator. https://arxiv.org/html/2611.34924v1#S4.E28

import Mathlib

open NormedSpace

theorem XerothNullConeSources.ordered_pulse_contact_second_derivative {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (A B C : E) :
    deriv (deriv (fun j : ℝ =>
      (exp (j • B) * exp ((j^2 / 2) • C)) * exp (j • A))) 0 =
      C + B*B + (B*A + B*A) + A*A := by sorry
