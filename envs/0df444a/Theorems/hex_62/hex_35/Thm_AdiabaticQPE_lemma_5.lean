-- Prove2me | Theorems.hex_62.hex_35.Thm_AdiabaticQPE_lemma_5
-- name    : AdiabaticQPE.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:49.383422+00:00
-- url     : https://prove2.me/theorems/623504c0-7833-5f1b-b556-d387f1c09f1d
-- title:
--   Lemma 5 — inverting the near-exponential bound
-- statement:
--   Fix $q>1$ and $c>0$. There is a constant $C_q>0$ such that for every $L\ge1$ the choice
--   $$
--   A=C_qL[\log(e+L)]^q\qquad(64)
--   $$
--   implies
--   $$
--   \exp\!\Big(-c\,\frac{A}{[\log(e+A)]^q}\Big)\le e^{-L}\qquad(65).
--   $$
--
--   This converts the near-exponential leakage bound of Theorem 1 into the choice of the adiabatic parameter in Theorem 2: an overhead $L[\log(e+L)]^q$ buys a leakage $e^{-L}$.
--
--   Differences from the source:
--   - encoding: 'there is a constant $C_q$' → $\exists C_q>0$; reason: $A$ is a positive adiabatic parameter; a positive constant is what the lemma provides
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Lemma 5, p. 14

import Mathlib

namespace AdiabaticQPE

/-- **Lemma 5 (Inverting the near-exponential bound)**, arXiv:2605.22770v1, p. 14,
Eqs. (64)–(65). For `q > 1` and `c > 0` there is `C_q > 0` such that for every `L ≥ 1`, the
choice `A = C_q L [log(e + L)]^q` gives `exp(−c A / [log(e + A)]^q) ≤ e^{−L}`. -/
theorem lemma_5 (q c : ℝ) (hq : 1 < q) (hc : 0 < c) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ L : ℝ, 1 ≤ L →
      Real.exp (-(c * (Cq * L * Real.log (Real.exp 1 + L) ^ q) /
          Real.log (Real.exp 1 + Cq * L * Real.log (Real.exp 1 + L) ^ q) ^ q)) ≤
        Real.exp (-L) := by sorry

end AdiabaticQPE
