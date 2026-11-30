-- Prove2me | Theorems.hex_61.hex_93.Thm_StudentTeacher976_Adaptivity_advised_selector_from_causal_teacher_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_selector_from_causal_teacher_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:36:37.705169+00:00
-- url     : https://prove2.me/theorems/619345b8-0e87-5e03-a8cc-1b43b6e471b4
-- title:
--   An advised causal teacher honest on its actual domain runs yields a selector
-- statement:
--   Let $P$ be a refutable presentation of a search relation $R$ at hierarchy level $i$, and let $r,q$ be polynomial-time resource functions. Fix an arbitrary input domain $D$. A student $f$ and a causal teacher $\theta$ have polynomial-advice level-$i$ oracle realizers; the teacher sees the input, round, all preceding reply batches and current simultaneous candidate batch.
--
--   Let $H_x$ be their actual recursively constructed history. On inputs in $D$, assume that before the round budget the actual student batches and teacher reply batches each have $q(\max\{1,|x|\})$ entries, and every teacher reply has the presentation's exact refutation width. Assume also that, for each input in $D$, the student wins against every complete legal history. Finally, require pointwise actual-run honesty: if an actual candidate passes its corresponding reply, that same candidate satisfies $R$.
--
--   Then a single polynomially clocked oracle selector with polynomial advice is correct throughout $D$:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\quad\forall x\in D,\quad R(x,S(x)).$$
--
--   The candidate-count and teacher contracts concern actual prefixes only. The winning condition is required only on $D$, which need not be decidable. The global program clock and length-uniform advice apply to all raw inputs. Existence of the efficient teacher is an explicit premise, not a consequence of presentation faithfulness.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal simultaneous queries and universal-history winning; Section3.1 pp20–21 advice-based simulation of actual teacher runs. Derived selector criterion with explicit advised causal teacher, actual-run contracts and domain-restricted winning.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_selector_from_causal_teacher_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length → (f x t (H x t)).length=resource q x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=resource q x.length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) →
    (∀ x∈domain,∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x∈domain,R x (S x) := by sorry
