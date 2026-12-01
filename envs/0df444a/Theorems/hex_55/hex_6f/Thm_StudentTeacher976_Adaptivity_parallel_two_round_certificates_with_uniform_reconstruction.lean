-- Prove2me | Theorems.hex_55.hex_6f.Thm_StudentTeacher976_Adaptivity_parallel_two_round_certificates_with_uniform_reconstruction
-- name    : StudentTeacher976.Adaptivity.parallel_two_round_certificates_with_uniform_reconstruction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:09:04.70537+00:00
-- url     : https://prove2.me/theorems/556f5b29-e94d-5035-8e2f-ab8fe5894e8c
-- title:
--   Two-round certificates reconstruct a polynomially bounded output batch
-- statement:
--   Let $P$ be a level-$i$ refutable presentation of a total search relation $R$, and let $f$ be a uniform student winning its two-round game with polynomial-time query count $q$. On every legal prefix of rounds zero and one, assume that $f$ outputs exactly $Q(x)=q(\max\{1,|x|\})$ candidates. There exist polynomials $c,b$, a word-valued uniform oracle function $D$, a batch-valued function $E$ with a uniform oracle program for its encoding, and a predicate $V$ whose canonical triple language belongs to $\Delta_{i+1}^p$, with
--
--   $$D(x)=\langle f(x,0,\varnothing)\rangle,$$
--
--   $$V(x,Y,z)\Longrightarrow Y=\langle E(\langle x,z\rangle)\rangle,$$
--
--   and
--
--   $$|z|=c(|x|)\Longrightarrow |\langle E(\langle x,z\rangle)\rangle|\le b(|x|).$$
--
--   Every accepted batch has the prescribed size and contains a genuine answer:
--
--   $$V(x,\langle B\rangle,z)\Longrightarrow |B|=Q(x)\ \land\ \exists j<Q(x)\;R(x,B_j).$$
--
--   If every initial candidate is invalid, some batch has an exact-width certificate:
--
--   $$\bigl[\forall j<Q(x)\;\neg R(x,f(x,0,\varnothing)_j)\bigr]\Longrightarrow
--   \exists B\;\exists z\in\{0,1\}^{c(|x|)}\;V(x,\langle B\rangle,z).$$
--
--   Thus the output batch can be reconstructed uniformly from the certificate and has a code bounded in the original input length. This interface supports efficient postprocessing of a whole simultaneous batch. It makes no assertion that a valid position can be selected efficiently. The raw input length determines all resource and certificate bounds, including on empty inputs; zero reply widths are included. No StudentShape answer-bound or terminal-rejection clause is assumed beyond the two explicit candidate-count conditions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7 (one uniform student and simultaneous batches), §3.1 p.20 (polynomially many candidate tuples and their consolidation). Derived two-round operational certificate interface: the second output batch is the actual uniform student output on a certified first reply batch, with its polynomial code bound made explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.parallel_two_round_certificates_with_uniform_reconstruction (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f) :
    ∃ (c b : Polynomial ℕ) (D : Word → Word) (E : Word → List Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ InFP i (fun s => tup (E s)) ∧ {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i ∧
      (∀ x,D x=tup (f x 0 [])) ∧
      (∀ x Y z,V x Y z → Y=tup (E (tup [x,z]))) ∧
      (∀ x z,z.length=c.eval x.length → (tup (E (tup [x,z]))).length≤b.eval x.length) ∧
      (∀ (x : Word) (B : List Word) (z : Word),V x (tup B) z →
        B.length=resource q x.length ∧ ∃ j,j<resource q x.length ∧ R x (B.getD j [])) ∧
      (∀ x,(∀ j,j<resource q x.length → ¬R x ((f x 0 []).getD j [])) →
        ∃ (B : List Word) (z : Word),z.length=c.eval x.length ∧ V x (tup B) z) := by sorry
