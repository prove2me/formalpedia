-- Prove2me | Theorems.hex_7c.hex_66.Thm_StudentTeacher976_Adaptivity_winning_games_with_refutation_menus_give_selectors
-- name    : StudentTeacher976.Adaptivity.winning_games_with_refutation_menus_give_selectors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:20:20.214122+00:00
-- url     : https://prove2.me/theorems/7c66fc50-d35b-5b86-9960-4094d704bc92
-- title:
--   Winning games with efficient refutation menus have same-level selectors
-- statement:
--   Fix a refutable presentation $P$ of a total search relation $R$ at level $i$. Suppose a uniform same-level oracle program supplies, for every input-candidate pair, a menu of replies of the prescribed exact width, covering every invalid candidate by at least one failing reply. Let $r,q$ be polynomial-time unary resource functions. If a uniform student of the required shape wins for $P$ with those resources, then $R$ has a uniform same-level oracle selector:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}\ \forall x:\ R(x,S(x)).$$
--
--   All menu and winning hypotheses concern the same presentation. The menu generator and the student are fixed before all inputs; coverage is explicit and is not inferred from faithfulness. This gives a sufficient operational condition for converting an interactive witnessing computation into an ordinary selector.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and Section3.1 pp20–22, honest replies and simulation of a uniform student. Derived sufficient simulation criterion with the efficient covering-menu hypothesis explicit; the source teacher remains unrestricted and no generic menu construction is assumed.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.winning_games_with_refutation_menus_give_selectors (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (G : Word → List Word) (hG : InFP i (fun s => tup (G s)))
    (hwidth : ∀ x y z, z ∈ G (tup [x,y]) →
      z.length=P.refutationLength.eval x.length)
    (hcover : ∀ x y, ¬ R x y → ∃ z ∈ G (tup [x,y]), ¬ P.test x y z) 
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) :
    ∃ S : Word → Word, InFP i S ∧ ∀ x, R x (S x) := by sorry
