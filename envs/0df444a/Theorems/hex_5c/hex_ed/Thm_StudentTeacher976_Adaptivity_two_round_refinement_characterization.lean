-- Prove2me | Theorems.hex_5c.hex_ed.Thm_StudentTeacher976_Adaptivity_two_round_refinement_characterization
-- name    : StudentTeacher976.Adaptivity.two_round_refinement_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:15:46.478212+00:00
-- url     : https://prove2.me/theorems/5ced966d-228e-5ae5-bf40-f49fbbc276a4
-- title:
--   Two-round games are exactly conditional certified refinements of an efficient default
-- statement:
--   Fix $i\ge0$ and a binary-word search relation $R$. The following are equivalent:
--
--   $$
--   R\in\mathrm{ST}^{\Sigma_i^p}[2,1],
--   $$
--
--   and the existence of a faithful total refutable presentation of $R$, a uniform default function $D\in\mathrm{FP}^{\Sigma_i^p}$, a polynomial $c$, and a certificate predicate $V$ whose encoded graph is in $\Delta_{i+1}^p$, satisfying
--
--   $$
--   |v|=c(|x|)\ \wedge\ V(x,y,v)\quad\Longrightarrow\quad R(x,y),
--   $$
--
--   and
--
--   $$
--   \neg R(x,D(x))\quad\Longrightarrow\quad
--   \exists y\;\exists v\in\{0,1\}^{c(|x|)}\;V(x,y,v).
--   $$
--
--   The presentation includes totality on every input and one polynomial bound on every valid answer. All programs, oracle languages, and polynomial bounds are fixed before inputs. The default need not be a valid answer everywhere. Certificates are required only on inputs where the default is invalid; no certificate is required for every valid answer or for every input.
--
--   This characterizes the underlying relations admitting some two-round, one-query presentation. It makes the conditional positive-information content of a two-round strategy explicit, including the empty input and zero-width refutations.
--
--   **Formalization Note.** This is a derived two-round characterization of Definition 1.2, rather than a separately numbered theorem of the source. It supplies the converse to the efficient-default certificate construction. It does not assert that a game with an arbitrary larger round budget has such certificates.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), Definitions 1.1–1.2, pp.6–7 (two-round, one-query specialization), and §3.1 pp.19–20 (refutation and terminal-success semantics), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived necessary-and-sufficient certificate characterization of the defined model; converse to the mission efficient-default certificate construction.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.two_round_refinement_characterization (i : ℕ) (R : SearchRelation) :
    R ∈ ST i (fun _ => 2) (fun _ => 1) ↔
      ∃ (P : RefutablePresentation i R) (c : Polynomial ℕ)
        (V : Word → Word → Word → Prop) (D : Word → Word),
        InFP i D ∧ {s | ∃ x y z, s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
        (∀ x y z, z.length=c.eval x.length → V x y z → R x y) ∧
        (∀ x, ¬ R x (D x) → ∃ y z, z.length=c.eval x.length ∧ V x y z) := by sorry
