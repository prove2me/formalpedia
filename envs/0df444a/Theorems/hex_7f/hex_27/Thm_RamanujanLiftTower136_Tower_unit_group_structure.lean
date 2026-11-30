-- Prove2me | Theorems.hex_7f.hex_27.Thm_RamanujanLiftTower136_Tower_unit_group_structure
-- name    : RamanujanLiftTower136.Tower.unit_group_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:56.676992+00:00
-- url     : https://prove2.me/theorems/7f276752-5723-51c6-9188-59fd138052d1
-- title:
--   Prop 3.3: $\mathcal O_F^\times=\pm\varepsilon_0^{\mathbb Z}$ with $\varepsilon_0=4+\sqrt{17}$, and totally positive units are squares
-- statement:
--   This is the unit computation in the proof of Proposition 3.3: the units of $\mathcal O_F$, $F=\mathbb Q(\sqrt{17})$, are $\pm\varepsilon_0^k$ with $\varepsilon_0=4+\sqrt{17}$, and the totally positive units are squares.
--
--   **Setting.** Every element of $\mathcal O_F=\mathbb Z[\tfrac{1+\sqrt{17}}2]$ can be written $w=(a+b\sqrt{17})/2$ with $a,b\in\mathbb Z$ of the same parity. Such a $w$ is a unit exactly when $N_{F/\mathbb Q}(w)=(a^2-17b^2)/4=\pm1$. We view $w$ through its first real embedding, and $w'=(a-b\sqrt{17})/2$ is the second.
--
--   **Statement.**
--
--   1. **Unit group.** If $a\equiv b\pmod 2$ and $a^2-17b^2=\pm4$, then
--   $$\frac{a+b\sqrt{17}}2=\pm(4+\sqrt{17})^k\qquad\text{for some }k\in\mathbb Z .$$
--
--   2. **Totally positive units are squares.** If moreover both embeddings $w=(a+b\sqrt{17})/2$ and $w'=(a-b\sqrt{17})/2$ are positive, then
--   $$w=\big((4+\sqrt{17})^k\big)^2\qquad\text{for some }k\in\mathbb Z .$$
--
--   The source proves this by showing that no unit has first embedding strictly between $1$ and $\varepsilon_0$, and by dividing a unit positive at the first embedding by a suitable power of $\varepsilon_0$. Since the second embedding of $\varepsilon_0$ is negative, the totally positive units are exactly $\varepsilon_0^{2k}$. This is used for narrow class number one, for normalizing the reduced norm of the generators in Lemma 4.1, and for scaling Hilbert modular matrices to determinant one in Section 5.
--
--   **Formalization Note** Elements of $F$ are represented through their first real embedding $a/2+(b/2)\sqrt{17}$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.6, proof of Proposition 3.3: 'Therefore there is no unit with first embedding strictly between 1 and ε0. Dividing any unit positive at the first embedding by a suitable power of ε0 places it in [1, ε0), so every such unit is a power of ε0. Since the second embedding of ε0 is negative, the totally positive units are exactly ε0^{2k}, hence are squares.' (following [KV26a, Lemma 7.1])

import Mathlib

theorem RamanujanLiftTower136.Tower.unit_group_structure :
    (∀ a b : ℤ, a ≡ b [ZMOD 2] → (a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4) →
      ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧
        ((a : ℝ) + b * Real.sqrt 17) / 2 = s * (4 + Real.sqrt 17) ^ k) ∧
    (∀ a b : ℤ, a ≡ b [ZMOD 2] → (a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4) →
      0 < ((a : ℝ) + b * Real.sqrt 17) / 2 → 0 < ((a : ℝ) - b * Real.sqrt 17) / 2 →
      ∃ k : ℤ, ((a : ℝ) + b * Real.sqrt 17) / 2 = ((4 + Real.sqrt 17) ^ k) ^ 2) := by sorry
