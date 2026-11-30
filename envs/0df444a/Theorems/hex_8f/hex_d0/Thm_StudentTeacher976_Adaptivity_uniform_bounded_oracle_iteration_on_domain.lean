-- Prove2me | Theorems.hex_8f.hex_d0.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration_on_domain
-- name    : StudentTeacher976.Adaptivity.uniform_bounded_oracle_iteration_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:37:54.867005+00:00
-- url     : https://prove2.me/theorems/8fd022a7-d2f1-56b0-9bbf-e309063741ab
-- title:
--   Uniform bounded-domain iteration has a globally clocked clipped realization
-- statement:
--   Fix a hierarchy level $i$, a uniform transition $F\in\mathrm{FP}^{\Sigma_i^p}$, and a pure polynomial-time preparation returning a unary iteration count $T(x)$ and initial word $s_0(x)$. Let $D$ be any domain. If a polynomial $B$ bounds the original orbit on that domain,
--
--   $$x\in D,\ 0\le j\le T(x)\quad\Longrightarrow\quad |F^j(s_0(x))|\le B(|x|),$$
--
--   then one uniform oracle function $G\in\mathrm{FP}^{\Sigma_i^p}$ satisfies
--
--   $$\forall x\in D:\quad G(x)=F^{T(x)}(s_0(x)).$$
--
--   The realizing finite oracle program has a global polynomial clock on all raw words. The domain need not be decidable and is not tested by the program. Correctness is required only on $D$; no off-domain orbit bound is assumed. Zero iterations and the empty input are included. This supplies the globally clocked realization of simulations whose semantic size bounds apply only on their intended inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform polynomial-time students and Section3.1 pp20–21 bounded known-witness simulation in Algorithm1. Standard explicit clipping realization of a uniformly bounded semantic computation, including malformed raw inputs outside its correctness domain.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.uniform_bounded_oracle_iteration_on_domain (i : ℕ) (F : Word → Word) (hF : InFP i F)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    ∃ G : Word → Word,InFP i G ∧ ∀ x∈D,G x=F^[(prep x).1] (prep x).2 := by sorry
