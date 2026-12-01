-- Prove2me | Theorems.hex_a2.hex_10.Thm_StudentTeacher976_Adaptivity_sigma_history_bounded_existential_closure
-- name    : StudentTeacher976.Adaptivity.sigma_history_bounded_existential_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:15:40.658154+00:00
-- url     : https://prove2.me/theorems/a2107f91-267e-52f0-a4a2-e376d96985ed
-- title:
--   Bounded legal histories preserve the next existential level
-- statement:
--   Let $i\ge0$, let $r,q$ be polynomial-time numerical length functions, and let $c$ be a polynomial with nonnegative integer coefficients. Let $V(x,y)$ have its canonical encoded-pair language in $\Sigma_{i+1}^p$. Write $\rho_r(n)=r(\max\{n,1\})$ and similarly for $q$, as in the game's empty-input convention. Then
--
--   $$\{x:\exists H\;[\operatorname{HistoryShape}(\rho_r(|x|),\rho_q(|x|),c(|x|),H)\ \land\ V(x,\langle H\rangle)]\}\in\Sigma_{i+1}^p.$$
--
--   Here $H$ is a complete history containing exactly the prescribed number of rounds and replies per round, every reply has exactly the prescribed width, and $\langle H\rangle$ is its self-delimiting nested tuple encoding. The history and the original predicate's existential certificate can be quantified within the same existential level. No student, teacher, winning condition or total-search assumption is needed.
--
--   The resource functions are evaluated at the raw input length. Zero round or query values, empty inputs and zero reply widths are included. This closure extends the deterministic-predicate history interface and is useful when several existential certificates accompany one legal transcript.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp19–20, polynomially bounded reply histories. Derived existential-history closure using Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4 and Section5.5 Theorem5.15, printed pp93 and98–99 (PDF pp5 and10–11), existential witness/oracle characterization.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_history_bounded_existential_closure (i : ℕ) (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (c : Polynomial ℕ) (V : Word → Word → Prop)
    (hV : {s | ∃ x y,s=tup [x,y] ∧ V x y}∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    {x : Word | ∃ H : List (List Word),
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      V x (tup (H.map tup))}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
