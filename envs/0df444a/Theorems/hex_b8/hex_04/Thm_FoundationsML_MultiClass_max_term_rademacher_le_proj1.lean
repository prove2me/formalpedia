-- Prove2me | Theorems.hex_b8.hex_04.Thm_FoundationsML_MultiClass_max_term_rademacher_le_proj1
-- name    : FoundationsML.MultiClass.max_term_rademacher_le_proj1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:22:48.477813+00:00
-- url     : https://prove2.me/theorems/b804b6f4-d3f5-42bb-bd91-688a08e88334
-- title:
--   Max term: $\widehat{\mathfrak R}_S(\max_y(h-2\rho 1_{y=f}))\le k\,\widehat{\mathfrak R}_S(\Pi_1(H))$
-- statement:
--   This is the bound on the "max term" in the proof of the multi-class margin bound (Theorem 9.2).
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge1$, let $H$ be a bounded family of scoring functions $h:\mathcal X\times\mathcal Y\to\mathbb R$ ($|h|\le M$), let $f:\mathcal X\to\mathcal Y$ be the target labeling, $\rho>0$, and $S=(x_1,\dots,x_m)$ a sample. Consider the class of functions
--   $$
--   x\longmapsto\max_{y\in\mathcal Y}\bigl(h(x,y)-2\rho\,1_{y=f(x)}\bigr),\qquad h\in H .
--   $$
--   Its empirical Rademacher complexity is at most $k$ times that of $\Pi_1(H)=\{x\mapsto h(x,y):y\in\mathcal Y,\ h\in H\}$:
--   $$
--   \widehat{\mathfrak R}_S\Bigl(\bigl\{x\mapsto\max_y(h(x,y)-2\rho 1_{y=f(x)}):h\in H\bigr\}\Bigr)\le k\,\widehat{\mathfrak R}_S(\Pi_1(H)).
--   $$
--
--   In the book's proof this is the second of two terms bounding $\mathfrak R_m(\widetilde H)$. The first (true-label) term is also at most $k\,\mathfrak R_m(\Pi_1(H))$. Together they give $\mathfrak R_m(\widetilde H)\le 2k\,\mathfrak R_m(\Pi_1(H))$, which produces the constant $4k/\rho$ in (9.10).
--
--   **Formalization Note.** $\widehat{\mathfrak R}_S$ is the platform's `EmpiricalRademacherComplexity`, and $\Pi_1(H)$ is `Proj1 H`. The maximum over the finite label set is a real `⨆`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, pp. 218-219 (PDF pp. 235-236), proof of Theorem 9.2: 'To bound the second term, we first apply lemma 9.1 ... since Rademacher variables are mean zero ... <= R_m(Pi_1(H))'.

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1

namespace FoundationsML.MultiClass
theorem max_term_rademacher_le_proj1 {X : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ h ∈ H,
          g = fun x => ⨆ y : Fin k, (h (x, y) - 2 * ρ * (if y = f x then 1 else 0))} S ≤
      (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S := by sorry

end FoundationsML.MultiClass
