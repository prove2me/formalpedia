-- Prove2me | Theorems.hex_c7.hex_54.Thm_FoundationsML_MultiClass_multilabel_margin_loss_rademacher_le_proj1
-- name    : FoundationsML.MultiClass.multilabel_margin_loss_rademacher_le_proj1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:35:41.665165+00:00
-- url     : https://prove2.me/theorems/c7543968-d285-4f53-95bc-fb2a6fb75258
-- title:
--   Multi-label margin loss: $\widehat{\mathfrak R}_S \le \frac1\rho\widehat{\mathfrak R}_S(\Pi_1(H))$
-- statement:
--   This is the Rademacher-complexity step of a multi-label margin bound (Exercise 9.1). The empirical Rademacher complexity of the averaged per-label margin losses is at most $\frac1\rho$ times that of $\Pi_1(H)$.
--
--   Let $\mathcal Y=\{-1,+1\}^k$ with $k\ge1$ labels, let $H\subseteq\mathbb R^{\mathcal X\times[k]}$ be a bounded family of scoring functions ($h(x,l)$ is the score of label $l$), let $f:\mathcal X\to\{-1,+1\}^k$ be a labeling with components $f(x)_l$, and let $\rho>0$. For $h\in H$ define the multi-label $\rho$-margin loss
--   $$
--   L_h(x)=\frac1k\sum_{l=1}^k\Phi_\rho\bigl(f(x)_l\,h(x,l)\bigr),
--   $$
--   and let $\Pi_1(H)=\{x\mapsto h(x,l):h\in H,\ l\in[k]\}$. Then for every sample $S=(x_1,\dots,x_m)$,
--   $$
--   \widehat{\mathfrak R}_S\bigl(\{L_h:h\in H\}\bigr)\le\frac1\rho\,\widehat{\mathfrak R}_S(\Pi_1(H)).
--   $$
--
--   The proof follows the technique of Theorem 9.2. The supremum of an average over labels is at most the average of the per-label suprema. Talagrand's lemma (Lemma 5.7) then applies with the $\frac1\rho$-Lipschitz maps $t\mapsto\Phi_\rho(f(x_i)_l\,t)$, and finally $\{h(\cdot,l)\}\subseteq\Pi_1(H)$.
--
--   **Formalization Note** Labels $\pm1$ are encoded as `Bool` via `if f x l then 1 else -1`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.1, p. 237, using the techniques of the proof of Theorem 9.2, pp. 217-219, and Lemma 5.7 (Talagrand), p. 93

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

namespace FoundationsML.MultiClass

theorem multilabel_margin_loss_rademacher_le_proj1 {X : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k → Bool) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ h ∈ H, g = fun x => (1 / (k : ℝ)) *
          ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l))} S ≤
      (1 / ρ) * EmpiricalRademacherComplexity (Proj1 H) S := by sorry

end FoundationsML.MultiClass
