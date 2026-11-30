-- Prove2me | Theorems.hex_75.hex_bd.Thm_NonmonotoneSubmod_SmoothLS_union_lower_27ths
-- name    : NonmonotoneSubmod.SmoothLS.union_lower_27ths
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-09-27T21:11:56.945635+00:00
-- url     : https://prove2.me/theorems/75bdffde-69a2-4e2c-9d18-9d7449ec3527
-- title:
--   §3.2, proof of Theorem 3.6 — lower bound on $\mathbf{E}[f(R \cup (B \cap C))]$ in 27ths
-- statement:
--   Let $f \ge 0$ be submodular on a finite ground set $X$, let $A, C \subseteq X$, $B = X \setminus A$, $R = \mathcal{R}(A, 1/3)$ (elements of $A$ sampled with probability $2/3$, elements of $B$ with probability $1/3$), and $\bar F = (A \setminus C) \cup (B \cap C)$. Then
--
--   $$
--   \mathbf{E}[f(R \cup (B \cap C))] \ge \tfrac{8}{27} f(A \cup C) + \tfrac{2}{27} f(B \cup C) + \tfrac{2}{27} f(B \cap C) + \tfrac{4}{27} f(C) + \tfrac{4}{27} f(\bar F) + \tfrac{1}{27} f(B).
--   $$
--
--   It is display (∗) applied to the submodular function $h(R) = f(R \cup (B \cap C))$ and the pieces $A \cap C$, $A \setminus C$, $B$, with the remaining terms dropped by nonnegativity.
--
--   **Formalization Note** $\mathbf{E}[f(R \cup D)]$ is the multilinear extension of $S \mapsto f(S \cup D)$ at the bias-$\tfrac13$ point of $A$; $B$ is written $A^{c}$.
-- source:
--   Feige, Mirrokni, Vondrák, Maximizing Non-Monotone Submodular Functions, SIAM J. Comput. 40(4), 2011, p. 1143, §3.2, proof of Theorem 3.6, second display after (∗); F̄ defined on p. 1144

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_ac.hex_a3.Def_NonmonotoneSubmod_SmoothLS_BiasedSample

namespace NonmonotoneSubmod.SmoothLS

/-- §3.2, proof of Theorem 3.6, p. 1143, second 27ths display (Feige–Mirrokni–Vondrák 2011). Let
`f ≥ 0` be submodular, `A, C ⊆ X`, `B = X \ A`, `R = R(A, 1/3)` and
`F̄ = (A \ C) ∪ (B ∩ C)`. Then
`E[f(R ∪ (B ∩ C))] ≥ (8/27) f(A ∪ C) + (2/27) f(B ∪ C) + (2/27) f(B ∩ C) + (4/27) f(C)
  + (4/27) f(F̄) + (1/27) f(B)`. -/
theorem union_lower_27ths {X : Type} [Fintype X] [DecidableEq X]
    (f : Finset X → ℝ) (hf0 : ∀ S, 0 ≤ f S) (hf : NonmonotoneSubmod.Shared.Submodular f) (A C : Finset X) :
    8 / 27 * f (A ∪ C) + 2 / 27 * f (Aᶜ ∪ C) + 2 / 27 * f (Aᶜ ∩ C) + 4 / 27 * f C +
        4 / 27 * f ((A \ C) ∪ (Aᶜ ∩ C)) + 1 / 27 * f Aᶜ ≤
      NonmonotoneSubmod.Shared.F (fun S => f (S ∪ (Aᶜ ∩ C))) (biasPt A (1 / 3)) := by sorry

end NonmonotoneSubmod.SmoothLS
