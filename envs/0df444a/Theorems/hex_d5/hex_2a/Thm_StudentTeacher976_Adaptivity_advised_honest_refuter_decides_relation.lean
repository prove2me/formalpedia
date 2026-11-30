-- Prove2me | Theorems.hex_d5.hex_2a.Thm_StudentTeacher976_Adaptivity_advised_honest_refuter_decides_relation
-- name    : StudentTeacher976.Adaptivity.advised_honest_refuter_decides_relation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:07.650827+00:00
-- url     : https://prove2.me/theorems/d52a0e62-e9e8-5c38-8a95-252625f1891e
-- title:
--   An honest refuter with polynomial advice decides the search relation
-- statement:
--   Fix a hierarchy level $i$ and a faithful refutation presentation $P$ of a total polynomially bounded binary search relation $R$. Let $\varphi$ be its $\Delta_{i+1}^p$ test and $b$ its exact refutation-width polynomial, so that
--
--   $$
--   R(x,y)\quad\Longleftrightarrow\quad\forall z\in\{0,1\}^{b(|x|)}\;\varphi(x,y,z).
--   $$
--
--   Suppose one function $\eta(x,y)$, computed by a fixed $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ program on encoded pairs, always returns a string of length $b(|x|)$. Assume it is honest: whenever $y$ is invalid, its reply refutes it. Equivalently,
--
--   $$
--   \varphi(x,y,\eta(x,y))\quad\Longrightarrow\quad R(x,y).
--   $$
--
--   Then the relation, viewed as a language of encoded pairs, is decidable in the same oracle class with polynomial advice:
--
--   $$
--   \{\langle x,y\rangle:R(x,y)\}\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   The decider has one fixed program, polynomial clock and advice bound; its advice depends only on the encoded pair length. Malformed pair encodings are rejected. No winning student or resource budget is assumed.
--
--   This derived consequence of Definitions1.1–1.2 separates the ability to evaluate a refutation test from the stronger ability to find honest refutations efficiently. Teacher computability is an explicit additional premise, not a restriction imposed by the source game model.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7. Derived decision consequence of the exact-width universal representation and an explicitly computable honest refuter; the latter hypothesis is not part of the unrestricted source teacher model.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_honest_refuter_decides_relation (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (refuter : Word → Word → Word)
    (hRefuter : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x y,T (tup [x,y])=refuter x y)
    (hwidth : ∀ x y,(refuter x y).length=P.refutationLength.eval x.length)
    (hsound : ∀ x y,P.test x y (refuter x y) → R x y) :
    {s | ∃ x y,s=tup [x,y] ∧ R x y}∈DeltaPoly i := by sorry
