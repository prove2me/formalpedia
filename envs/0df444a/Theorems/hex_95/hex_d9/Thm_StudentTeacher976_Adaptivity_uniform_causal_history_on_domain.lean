-- Prove2me | Theorems.hex_95.hex_d9.Thm_StudentTeacher976_Adaptivity_uniform_causal_history_on_domain
-- name    : StudentTeacher976.Adaptivity.uniform_causal_history_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:25:55.072463+00:00
-- url     : https://prove2.me/theorems/95d98d5c-3032-515a-91f5-af20aa5f524a
-- title:
--   Uniform simulation of a causal legal history on an arbitrary domain
-- statement:
--   Fix a refutable presentation $P$ at level $i$, polynomial-time round and query functions $r,q$, and a uniform student $f$ with the required candidate shape. Let $D$ be an arbitrary set of input words. A causal teacher sees the input, round number, complete preceding reply history and current simultaneous candidate batch, and is computed by one globally polynomially clocked level-$i$ oracle program.
--
--   Write its actual reply history recursively as
--
--   $$H_x(0)=[],\qquad H_x(t+1)=H_x(t)\mathbin{+\!+}[\theta(x,t,H_x(t),f(x,t,H_x(t)))].$$
--
--   Assume that, only for inputs in $D$ and actual prefixes before the round budget, the replies have one entry per candidate and every entry has the presentation's exact legal width. There is a single globally polynomially clocked function $U\in\mathrm{FP}^{\Sigma_i^p}$ agreeing on $D$ with the full encoded state:
--
--   $$\forall x\in D,\quad U(x)=\langle x,\langle\langle H_x(r(\max\{1,|x|\}))_t\rangle\rangle\rangle.$$
--
--   The inner encodings preserve the complete ordered list of reply batches. No winning or teacher-honesty assumption is required. Membership in $D$ need not be decidable, and no assertion is made that $U$ equals the unrestricted history outside $D$. This isolates the computational simulation step used before extracting a passing query or a valid relation answer.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform causal students and Section3.1 pp19–21 simulation of fixed teacher runs in polynomial time with supplied witnesses. Derived history-simulation lemma with explicit uniform causal-teacher and actual-run legality hypotheses; no efficient unrestricted-teacher existence assumption.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_history_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,
      U x=tup [x,tup ((H x (resource r x.length)).map tup)] := by sorry
