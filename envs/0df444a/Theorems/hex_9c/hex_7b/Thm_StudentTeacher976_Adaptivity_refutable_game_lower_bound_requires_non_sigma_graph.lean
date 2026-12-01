-- Prove2me | Theorems.hex_9c.hex_7b.Thm_StudentTeacher976_Adaptivity_refutable_game_lower_bound_requires_non_sigma_graph
-- name    : StudentTeacher976.Adaptivity.refutable_game_lower_bound_requires_non_sigma_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:05:34.05359+00:00
-- url     : https://prove2.me/theorems/9c7bd36f-40a7-554c-b3ae-a290e681c190
-- title:
--   Necessary graph complexity for an eventual-two-round game lower bound
-- statement:
--   Let $R(x,y)$ be a total binary-word search relation, and let a polynomial $b$ bound every permitted answer. Write
--
--   $$G_R=\{\langle x,y\rangle:R(x,y)\}.$$
--
--   Assume $G_R^{\mathrm c}\in\Sigma_{i+1}^p$, the graph-complement normal form equivalent to a faithful level-$i$ refutable presentation under these totality and boundedness hypotheses. Let $r,q$ be polynomial-time length functions with positive effective resources, and assume that some fixed $N$ satisfies
--
--   $$n\ge N\Longrightarrow r(\max\{1,n\})\ge2.$$
--
--   Then
--
--   $$R\notin\mathrm{ST}^{\Sigma_i^p}[r,q]\quad\Longrightarrow\quad G_R\notin\Sigma_{i+1}^p.$$
--
--   Thus a game lower bound beyond eventual availability of two rounds constrains the complexity of the underlying relation's validity graph. The nonmembership is an explicit hypothesis; this result does not establish it from a decision-hardness assumption. No monotonicity, unboundedness or sublinearity is required beyond the stated resource conditions, and no monotonicity or unboundedness of $q$ is needed.
--
--   **Formalization Note.** The complement is taken in the full language of binary words, including malformed pair encodings. Resources use their length-one values at the empty input. The finitely many lengths below $N$ are included in the resulting game membership construction used by the proof.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7, total bounded refutable relations and existence of a faithful presentation/student. Derived necessary condition using the graph-complement normal form, positive graph certificates, and the certified two-round resource construction; not an asserted lower bound or a replacement for Theorem1.4.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.refutable_game_lower_bound_requires_non_sigma_graph (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y) (hbound : ∀ x y,R x y → y.length ≤ b.eval x.length)
    (hco : ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n,1 ≤ resource r n) (hqpos : ∀ n,1 ≤ resource q n)
    (hevent : ∃ N : ℕ,∀ n,N ≤ n → 2 ≤ resource r n)
    (hnot : R∉ST i r q) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∉StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
