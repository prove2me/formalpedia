-- Prove2me | Theorems.hex_a9.hex_c1.Thm_FoundationsML_MultiClass_margin_loss_rademacher_le_proj1
-- name    : FoundationsML.MultiClass.margin_loss_rademacher_le_proj1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:43:17.415034+00:00
-- url     : https://prove2.me/theorems/a9c1b2ae-9db4-5146-bedf-2ef5c590d233
-- title:
--   Margin-loss contraction for multi-class Rademacher complexity (proof of Theorem 9.2)
-- statement:
--   Let $Y=\{1,\dots,k\}$ with $k\ge 2$, let $H\subseteq\mathbb R^{X\times Y}$ be a family of uniformly bounded scoring functions, let $f:X\to Y$ be a labeling function, fix $\rho>0$ and a sample $S=(x_1,\dots,x_m)\in X^m$. For $h\in H$ write $\rho_h(x,y)=h(x,y)-\max_{y'\ne y}h(x,y')$ for the multi-class margin and $\Phi_\rho$ for the $\rho$-margin loss. Then the empirical Rademacher complexity of the margin-loss family satisfies
--
--   $$
--   \widehat{\mathfrak R}_S\big(\{x\mapsto \Phi_\rho(\rho_h(x,f(x))) : h\in H\}\big)\;\le\;\frac{2k}{\rho}\,\widehat{\mathfrak R}_S\big(\Pi_1(H)\big),
--   $$
--
--   where $\Pi_1(H)=\{x\mapsto h(x,y): y\in Y,\ h\in H\}$.
--
--   This is the deterministic (per-sample) core of the proof of Theorem 9.2: the margin-loss family is first rewritten through the auxiliary margin $\rho_{\theta,h}$ with $\theta=2\rho$, Talagrand's lemma contributes the factor $1/\rho$, and the one-hot decomposition over labels together with Lemma 9.1 contributes the factor $2k$. Averaging it over samples gives $\mathfrak R_m(\widetilde H)\le \frac{2k}{\rho}\mathfrak R_m(\Pi_1(H))$ as used in the book.
--
--   **Formalization Note** The labels of the sample are $y_i=f(x_i)$. The empirical Rademacher complexity is the corrected `_v2` definition (supremum over exactly the family); `hHb` is Definition 3.1's boundedness of the family.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 9, proof of Theorem 9.2, pp. 217-219 (PDF pp. 234-236): the chain R_m(tilde H) <= (1/rho) R_m(H_theta) and R_m(H_theta) <= 2k R_m(Pi_1(H)), stated per sample S.

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

namespace FoundationsML.MultiClass

theorem margin_loss_rademacher_le_proj1 {X : Type*} (k : ℕ) (hk : 2 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ h ∈ H, g = fun x => MarginLossFunction ρ (MarginFunction h x (f x))} S ≤
      (2 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S := by sorry

end FoundationsML.MultiClass
