-- Prove2me | Theorems.hex_ac.hex_45.Thm_ClassicalSimQ_lemma_B_2
-- name    : ClassicalSimQ.lemma_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:20.719866+00:00
-- url     : https://prove2.me/theorems/ac45d709-f645-51a4-82f2-de50e894d6b5
-- title:
--   Lemma B.2 — zero-slope lemma: $a_{A,B}(0)=0$ forces $a_{A,B}(t)/t\to0$ and $a_{A,B}(t)/t\le8$
-- statement:
--   Let $A,B:\mathbb{CP}^3\to[0,1]$ be measurable and let
--   $$
--   a_{A,B}(t)=\int_{\mathbb{CP}^3\times\mathbb{CP}^3}A(x)B(y)\,d\eta_t(x,y),\qquad 0\le t<1,
--   $$
--   be their fixed-fidelity average. If $a_{A,B}(0)=0$, then
--   $$
--   \lim_{t\to0^+}\frac{a_{A,B}(t)}{t}=0
--   $$
--   and, for $0<t\le\tfrac12$,
--   $$
--   0\le\frac{a_{A,B}(t)}{t}\le 8.
--   $$
--
--   A fixed-fidelity average that vanishes at perfect exclusion cannot grow linearly in the fidelity. This is the analytic core of Theorems B.1 and C.5; it fails for $[-1,1]$-valued functions (Remark B.5).
--
--   Differences from the source:
--   - encoding: $A,B:\mathbb{CP}^3\to[0,1]$ measurable → real functions on `Ray 4`, measurable for the Borel σ-algebra, with $0\le A,B\le1$ pointwise; reason: same functions
--   - encoding: integral against $\eta_t$, the law of $(X,Y_t)$ (Eq. (77)) → integral over Haar $W\in U(4)$ of the integrand at $(X(W),Y_t(W))$; reason: change of variables for a push-forward measure; same value
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Lemma B.2, p. 18, Eqs. (80)-(82)

import Mathlib
import Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity

namespace ClassicalSimQ

/-- **Lemma B.2** (zero-slope lemma; de Gois, Santos and Vieira, arXiv:2609.04182v1, p. 18,
Eqs. (81)–(82)). Let `A, B : ℂP³ → [0, 1]` be measurable and `a_{A,B}(t) = ∫ A(x) B(y) dη_t(x, y)`
(Eq. (80)). If `a_{A,B}(0) = 0`, then `a_{A,B}(t)/t → 0` as `t → 0⁺`, and
`0 ≤ a_{A,B}(t)/t ≤ 8` for `0 < t ≤ 1/2`. -/
theorem lemma_B_2 (A B : Ray 4 → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hA01 : ∀ x, 0 ≤ A x ∧ A x ≤ 1) (hB01 : ∀ y, 0 ≤ B y ∧ B y ≤ 1)
    (h0 : fidAvg A B 0 = 0) :
    Filter.Tendsto (fun t => fidAvg A B t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ fidAvg A B t / t ∧ fidAvg A B t / t ≤ 8 := by sorry

end ClassicalSimQ
