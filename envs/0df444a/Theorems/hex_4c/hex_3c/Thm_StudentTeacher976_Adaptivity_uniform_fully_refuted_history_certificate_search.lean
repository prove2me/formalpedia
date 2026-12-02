-- Prove2me | Theorems.hex_4c.hex_3c.Thm_StudentTeacher976_Adaptivity_uniform_fully_refuted_history_certificate_search
-- name    : StudentTeacher976.Adaptivity.uniform_fully_refuted_history_certificate_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:01:54.112471+00:00
-- url     : https://prove2.me/theorems/4c3c55ac-1d38-522f-84d9-e99426017778
-- title:
--   Uniform next-level search for fully refuted complete histories
-- statement:
--   Let the predicate $\varphi(x,y,z)$ be decidable in $\Delta_{i+1}^p$, let $c$ be a polynomial certificate-width bound, and let $r,q$ be polynomial-time functions of unary input length. Fix one student $f$ uniformly computable in $\mathrm{FP}^{\Sigma_i^p}$. Assume that on every legal preceding history in the permitted round range, the student's batch has exactly the prescribed $q$ candidate positions.
--
--   Call a complete history $H$ fully refuted at $x$ if it has exactly $r(n_*)$ batches, each containing exactly $q(n_*)$ words of length $c(|x|)$, and
--
--   $$\forall t<r(n_*)\ \forall j<q(n_*)\quad
--   \neg\varphi\bigl(x,f(x,t,H\mathbin{\upharpoonright}t)_j,H_{t,j}\bigr),
--   \qquad n_*=\max\{1,|x|\}.$$
--
--   There exist a fixed polynomial $b$, a pure uniformly polynomial-time certificate decoder $E$, an original-level certificate predicate $V(x,z)$ and globally next-level polynomial-time programs $D,G$ such that
--
--   $$V(x,z)\quad\Longleftrightarrow\quad E(z)\text{ is a fully refuted complete history at }x,$$
--
--   $$\exists H\text{ fully refuted at }x\quad\Longleftrightarrow\quad
--   \exists z\in\{0,1\}^{b(|x|)}\ V(x,z),$$
--
--   and
--
--   $$D(x)=\mathsf{accept}\quad\Longleftrightarrow\quad
--   \exists H\text{ fully refuted at }x,$$
--
--   $$|G(x)|=b(|x|),\qquad
--   D(x)=\mathsf{accept}\ \Longrightarrow\ V(x,G(x)).$$
--
--   The canonical pair graph of $V$ belongs to $\Delta_{i+1}^p$. The decoder's encoded history output belongs to $\mathrm{FP}$, while $D,G$ belong to $\mathrm{FP}^{\Sigma_{i+1}^p}$. All programs, clocks and bounds are fixed before their inputs. Certificate soundness holds for every word $z$; the completeness certificate is padded to the exact prescribed length.
--
--   This provides uniform detection and witness search for a student's losing complete histories. It applies to an arbitrary original-level predicate, without assuming it faithfully presents a relation, and adds no candidate-length or terminal-student-shape hypothesis. It retains the original raw input length, the length-one resource convention on the empty input, and raw-length certificate widths. It does not produce an original-level refuter or solve the separation theorem.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (uniform students, polynomial-sized complete reply histories, and universal disjunction of tests), §3.1 pp19–20 (finite student-teacher executions). Derived original-level certificate interface and one-higher-level uniform search for fully refuted complete histories; the higher search level is explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_fully_refuted_history_certificate_search (i : ℕ) (test : Word→Word→Word→Prop)
    (heff : {s | ∃ x y z,s=tup [x,y,z] ∧ test x y z}∈Delta i) (c : Polynomial ℕ)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (f x t H).length=resource q x.length) :
    ∃ (b : Polynomial ℕ) (E : Word→List (List Word)) (V : Word→Word→Prop) (D G : Word→Word),
      InFP 0 (fun z => tup ((E z).map tup)) ∧
      {s | ∃ x z,s=tup [x,z] ∧ V x z}∈Delta i ∧
      InFP (i+1) D ∧ InFP (i+1) G ∧
      (∀ x z,V x z ↔
        HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) (E z) ∧
        ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
          ¬test x ((f x t ((E z).take t)).getD j []) (((E z).getD t []).getD j [])) ∧
      (∀ x,(∃ H : List (List Word),
          HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
          ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
            ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) ↔
        ∃ z : Word,z.length=b.eval x.length ∧ V x z) ∧
      ∀ x,(G x).length=b.eval x.length ∧
        ((D x).headD false=true ↔ ∃ H : List (List Word),
          HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
          ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
            ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) ∧
        ((D x).headD false=true → V x (G x)) := by sorry
