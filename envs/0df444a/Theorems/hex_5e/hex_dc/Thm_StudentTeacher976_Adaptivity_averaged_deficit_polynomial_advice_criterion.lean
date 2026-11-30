-- Prove2me | Theorems.hex_5e.hex_dc.Thm_StudentTeacher976_Adaptivity_averaged_deficit_polynomial_advice_criterion
-- name    : StudentTeacher976.Adaptivity.averaged_deficit_polynomial_advice_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:06:31.781655+00:00
-- url     : https://prove2.me/theorems/5edc9b5c-2dee-5fde-a303-58c528c2fd48
-- title:
--   Polynomial advice from eventual inverse-polynomial mean deficits
-- statement:
--   Fix a level $i$, a witness presentation $W$ of a language $L$, an admissible query function $q$, and one advised uniform tuple student $f$. Let $\kappa(n)$ and $\sigma(n)$ be positive polynomially bounded integer functions on positive lengths. Let $b(n)$ be polynomially bounded with $b(n)\ge\kappa(n)-1$. Let $E_n$ be exceptional-word lists of polynomially bounded cardinality.
--
--   Suppose that, for every sufficiently large positive $n$, the student has the published shape at tuple width $\kappa(n)$ and raw size $n\kappa(n)$. Suppose also that every finite set $V$ of positive $n$-bit words avoiding $E_n$, with $|V|>b(n)$, satisfies
--
--   $$\binom{|V|}{\kappa(n)}\le\sigma(n)\sum_{\substack{T\subseteq V\\|T|=\kappa(n)}}\bigl(\kappa(n)-|\operatorname{trace}(T)|\bigr).$$
--
--   Then
--
--   $$L\in\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   The average-deficit hypothesis is an inverse-polynomial lower bound. The width choices, scale factors, residual thresholds and exceptional lists may be noncomputable; their polynomial bounds are fixed before the input. The resulting advice is one string per input length, used by one fixed same-level oracle machine. Exceptional lists require only a count bound; the proof filters the relevant query lengths when patching them.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, good-pair averages, polynomial reference-and-witness advice, and Algorithm1. Generalized global advice criterion using inverse-polynomial actual mean deficits outside polynomial-count exceptional sets and beyond a fixed initial-length threshold.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.averaged_deficit_polynomial_advice_criterion (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (q : ℕ → ℕ) (hq : AdmissibleQueries q) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (κ σ b : ℕ → ℕ) (e : ℕ) (p B cE : Polynomial ℕ)
    (hκ : ∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e)
    (hσ : ∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n)
    (hb : ∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n)
    (E : ℕ → List Word) (hE : ∀ n, (E n).length ≤ cE.eval n) (N : ℕ)
    (hstudents : ∀ n : ℕ, N ≤ n → 0 < n →
      TupleStudentShape W n (κ n) (resource q (n*κ n)) f ∧
      ∀ V : Finset Word, (∀ a ∈ V, a ∈ positiveInputs W n) →
        (∀ a ∈ V, a ∉ E n) → b n < V.card →
        V.card.choose (κ n) ≤ σ n * (∑ T ∈ V.powersetCard (κ n),
          (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length))) :
    L ∈ DeltaPoly i := by sorry
