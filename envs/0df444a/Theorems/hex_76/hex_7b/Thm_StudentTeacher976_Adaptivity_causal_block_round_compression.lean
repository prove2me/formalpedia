-- Prove2me | Theorems.hex_76.hex_7b.Thm_StudentTeacher976_Adaptivity_causal_block_round_compression
-- name    : StudentTeacher976.Adaptivity.causal_block_round_compression
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:10:09.865433+00:00
-- url     : https://prove2.me/theorems/767b5d2c-599a-5d4c-8943-da2a507e165b
-- title:
--   Causal compression of rounds that ignore replies within each block
-- statement:
--   Let $P$ be a faithful refutable presentation of a relation $R$ at hierarchy level $i$. Let $b,\ell,q$ be polynomial-time functions of unary input length, with positive block size $\ell$ and query count $q$ under the length-one convention for the empty input. Suppose a uniform shaped student $f$ wins through $P$ with resource functions
--
--   $$\bigl(b(n)\ell(n),\ q(n)\bigr).$$
--
--   Partition the original rounds into consecutive blocks of $\ell(n)$ rounds. Assume that at each original round, the output depends on a legal preceding history only through its prefix before the current block. More precisely, at raw input $x$, put $n_*=\max\{1,|x|\}$. If $a<b(n_*)\ell(n_*)$ and $H,K$ are legal preceding histories of $a$ rounds satisfying
--
--   $$H\mathbin{\upharpoonright}\Bigl(\Bigl\lfloor\frac{a}{\ell(n_*)}\Bigr\rfloor\ell(n_*)\Bigr)
--   =K\mathbin{\upharpoonright}\Bigl(\Bigl\lfloor\frac{a}{\ell(n_*)}\Bigr\rfloor\ell(n_*)\Bigr),$$
--
--   assume $f(x,a,H)=f(x,a,K)$.
--
--   Then there exists a uniform shaped winning student through the same presentation $P$ with resources
--
--   $$\bigl(b(n),\ \ell(n)q(n)\bigr).$$
--
--   The input word and its raw length are unchanged. Candidate bounds and certificate widths are those of the original presentation and student; the certificate polynomial is still evaluated at the original raw length, including zero. The compressed student rejects after its $b$ rounds. Its machine remains globally polynomial-time on all encoded inputs, including malformed ones.
--
--   The within-block dependency condition is explicit. Winning alone does not supply it. The theorem permits adaptation between blocks but does not compress arbitrary adaptive rounds.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (causal simultaneous-query batches and universal complete histories), §1.2.1 pp6–8 (adaptivity versus parallelism), §3.1 p20 (only preceding replies enter student queries). Derived exact block-regrouping proposition with explicit dependence only on the prefix before each block; no assertion that all winning students satisfy that restriction.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.causal_block_round_compression (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (b L q : ℕ→ℕ) (hb : PolyTimeLength b) (hL : PolyTimeLength L) (hq : PolyTimeLength q)
    (hLpos : ∀ n,0<resource L n) (hqpos : ∀ n,0<resource q n)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P (fun n => b n*L n) q f)
    (hwin : StudentWins P (fun n => b n*L n) q f)
    (hlag : ∀ x a H K,a<resource b x.length*resource L x.length →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) K →
      H.take (a/resource L x.length*resource L x.length)=K.take (a/resource L x.length*resource L x.length) →
      f x a H=f x a K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P b (fun n => L n*q n) g ∧
      StudentWins P b (fun n => L n*q n) g := by sorry
