-- Prove2me | Theorems.hex_65.hex_4f.Thm_StudentTeacher976_Adaptivity_sparse_error_robust_hard_language
-- name    : StudentTeacher976.Adaptivity.sparse_error_robust_hard_language
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:38:24.866001+00:00
-- url     : https://prove2.me/theorems/654f6377-1e5b-588b-8650-903ef10fc1a7
-- title:
--   One hard language resists polynomial-count exceptional inputs
-- statement:
--   Assume $\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}$. There is one language $L\in\Sigma_{i+1}^p$, chosen before all decision procedures and exception lists, such that no advised original-level procedure decides $L$ correctly outside polynomially many exceptional inputs of each length.
--
--   More precisely, for every $f\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ there do not exist lists $C_n$ and one polynomial $c$ with
--
--   $$|C_n|\le c(n),\qquad
--   x\notin C_{|x|}\Longrightarrow
--   \bigl(x\in L\ \Longleftrightarrow\ (f(x))_0=1\bigr).$$
--
--   Neither computability nor word-width bounds are imposed on the exception lists. This robust version of decision hardness supports the source's argument after a sound advice procedure is constructed with only a polynomial residual of unresolved inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 (decision-class hardness) and Section3.1 pp20–21 (polynomial residual stored in the advice reference set Q). Derived robustness consequence of the hardness assumption and finite length-uniform advice correction.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sparse_error_robust_hard_language (i : ℕ)
    (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ L : Language, L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ f : Word → Word, AdviceComputations.InFPAdvice i f →
        ¬∃ (C : ℕ → List Word) (c : Polynomial ℕ),
          (∀ n,(C n).length≤c.eval n) ∧
          ∀ x,x∉C x.length → (x∈L ↔ (f x).headD false=true) := by sorry
