-- Prove2me | Theorems.hex_d6.hex_1d.Thm_StudentTeacher976_Adaptivity_advised_selector_nonexistence_iff_superpolynomial_failures
-- name    : StudentTeacher976.Adaptivity.advised_selector_nonexistence_iff_superpolynomial_failures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:49:50.983827+00:00
-- url     : https://prove2.me/theorems/d61df031-d70e-56c8-a4f2-b083e654a490
-- title:
--   No advised search selector exactly when every candidate has superpolynomial failures
-- statement:
--   Let $R$ be a total search relation with a polynomial bound $b$ on the length of at least one valid answer for each input. Fix a hierarchy level $i$. The relation has no globally correct selector computable at level $i$ with polynomial advice if and only if every advised candidate function has superpolynomially many failed inputs at arbitrarily large lengths:
--
--   $$\begin{aligned}
--   &\neg\exists f\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\;\forall x\;R(x,f(x))\\
--   &\quad\Longleftrightarrow\quad
--   \forall f\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\;\forall p\in\mathbb N[X]\;\forall N\;\exists n\ge\max\{1,N\}\;\exists V\subseteq\{0,1\}^n:\\
--   &\hspace{5cm}|V|>p(n)\quad\text{and}\quad\forall x\in V\;\neg R(x,f(x)).
--   \end{aligned}$$
--
--   Here $V$ is a finite set of distinct inputs, $p$ is any polynomial with nonnegative integer coefficients, and advice is fixed by input length. No hardness assumption is proved by this equivalence. It describes the exact error-set consequence of the stated selector nonexistence and generalizes the corresponding decision-language criterion to bounded total search.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 bounded total search; Section3.1 pp20–21 polynomial-count advice and stored witness values; AppendixA pp39–40 finite exceptional sizes. Derived robust total-search selector criterion from polynomial-exception witness-table repair; word-valued generalization of the decision-error criterion in the development.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.advised_selector_nonexistence_iff_superpolynomial_failures (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y ∧ y.length≤b.eval x.length) :
    (¬ ∃ f : Word → Word,AdviceComputations.InFPAdvice i f ∧ ∀ x,R x (f x)) ↔
      ∀ f : Word → Word,AdviceComputations.InFPAdvice i f →
        ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ R x (f x)) ∧ p.eval n<V.card := by sorry
