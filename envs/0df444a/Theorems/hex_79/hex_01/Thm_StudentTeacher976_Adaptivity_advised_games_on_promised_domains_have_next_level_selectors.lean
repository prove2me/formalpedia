-- Prove2me | Theorems.hex_79.hex_01.Thm_StudentTeacher976_Adaptivity_advised_games_on_promised_domains_have_next_level_selectors
-- name    : StudentTeacher976.Adaptivity.advised_games_on_promised_domains_have_next_level_selectors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:30:47.610623+00:00
-- url     : https://prove2.me/theorems/7901b818-b889-597c-95d9-e366355bfa3d
-- title:
--   Advised games on promised domains admit globally clocked next-level selectors
-- statement:
--   Fix a hierarchy level $i$, an underlying relation $R$ with an original-level faithful refutable presentation $P$, polynomial-time unary resource functions $r,q$, and an arbitrary input domain $A$. Suppose a student has one original-level advised realizer on serialized calls. Assume only the following game conditions on $A$:
--
--   1. For every $x\in A$, every round below the budget and every legal preceding history, the student outputs exactly $q$ candidates.
--   2. For every $x\in A$ and every complete legal reply history, the student has a passing candidate at some permitted round and coordinate.
--
--   Then there is one globally clocked advised next-level word function satisfying
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_{i+1}^p}/\mathrm{poly}\quad
--   \forall x\in A\quad R(x,S(x)).$$
--
--   The domain need not be decidable, and the selector's computational clock holds on all input words, including outside $A$. The student need not satisfy a global candidate-output bound or rejection rule after the round budget. Its realizer is still globally clocked on every serialized input, with advice shared by call length. Exact query counts and universal winning histories are required only on the domain. Resource values on empty inputs retain the existing length-one convention.
--
--   This promised-domain search upper bound generalizes the full-shape advised-game upper bound. It preserves the additional oracle level and does not compute original-level honest replies from winning.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal universal-history games; §3.1 pp20–21 positive input universe and advised simulations on the required inputs. Derived promised-domain extension of the verified next-level game-selector upper bound, using a constructed honest next-level teacher and the published operational advised domain selector. Arbitrary domain and weakened shape premises are explicit; the original global clock requirement is preserved.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_games_on_promised_domains_have_next_level_selectors (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (domain : Set Word) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hcount : ∀ x∈domain,∀ t H,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : ∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x∈domain,R x (S x) := by sorry
