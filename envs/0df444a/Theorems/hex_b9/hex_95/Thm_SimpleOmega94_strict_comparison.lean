-- Prove2me | Theorems.hex_b9.hex_95.Thm_SimpleOmega94_strict_comparison
-- name    : SimpleOmega94.strict_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:35:08.818529+00:00
-- url     : https://prove2.me/theorems/b9957e51-84b1-55a8-a7c1-d9ab310b0c50
-- title:
--   Strict comparison in an abstract Strassen preorder
-- statement:
--   Let $(R, \le)$ be an abstract Strassen preorder with asymptotic spectrum $\mathcal{X}(R, \le)$. If two nonzero elements $a, b \in R$ satisfy the strict spectral inequality
--
--   $$\varphi(a) < \varphi(b) \qquad \text{for all } \varphi \in \mathcal{X}(R, \le),$$
--
--   then there exists a positive integer $C \ge 1$ such that
--
--   $$a^j \le C \cdot b^j \qquad \text{for all } j \ge 1.$$
-- source:
--   Self-contained proof of omega = 9/4 (omega_94_simple_proof.tex), Section 1.1, Lemma 1.2 (eq. 1.1)

import Definitions.hex_13.hex_e3.Def_mme_duality

set_option autoImplicit false

namespace SimpleOmega94

theorem strict_comparison {R : Type 1} [CommSemiring R] (P : MME.StrassenPreorder R)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : ∀ φ : MME.AsymptoticSpectrumPoint R P, φ a < φ b) :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → P.le (a ^ j) ((C : R) * b ^ j) := by
  sorry

end SimpleOmega94
