-- Prove2me | Theorems.hex_59.hex_6b.Thm_SelectiveDisclosure_recvInfo_full_length
-- name    : SelectiveDisclosure.recvInfo_full_length
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:08:10.534348+00:00
-- url     : https://prove2.me/theorems/596bab90-b529-5026-93f2-bbd49962d824
-- title:
--   Only the largest type reaches full-length receiver sets
-- statement:
--   Let $p\in\Delta(\mathbb N)$ be the distribution of the sender's type (the number of additional experiments she may run), and suppose its support is bounded by $N$, i.e. $p(t)=0$ for every $t>N$. Let $h$ be a receiver information set of maximal length $N+1$: the initial pair followed by $N$ disclosed additional pairs.
--
--   Then every feasible play $P=(\theta,t,h^s,D)$ whose disclosed history is $h$ has
--
--   $$
--   t = N,\qquad h^s = h,\qquad D=\{1,\dots,N\}.
--   $$
--
--   In words, only the largest type can reach a receiver set of full length, and only by running exactly the experiments shown and disclosing all of them. Consequently every conditional probability system induced by any sender strategy assigns to such a set the naive (Bayes) posterior $\hat\pi_h$; this is used in the existence construction for bounded type supports (footnote 10), where the receiver's belief at full-length sets must equal the naive posterior.
--
--   **Formalization Note** Feasibility of a play includes $p(t)\neq 0$, $|h^s|\le t+1$ and $D\subseteq\{1,\dots,|h^s|-1\}$; the disclosed history keeps the initial pair and the additional pairs whose indices lie in $D$.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, footnote 10 (p. 10, PDF 11) and the constructive proof of Theorem 1(1) (Appendix D); structural lemma for the bounded-support case

import Mathlib
import Definitions.hex_a1.hex_f4.Def_SelectiveDisclosure_Play

namespace SelectiveDisclosure

theorem recvInfo_full_length {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (p : PMF ℕ) (N : ℕ)
    (hmax : ∀ t, N < t → p t = 0) (h : Hist Θ) (hl : h.length = N + 1) (P : Play Θ)
    (hP : P ∈ Play.recvInfo p h) :
    P.t = N ∧ P.hs = h ∧ P.D = Finset.Icc 1 N := by sorry

end SelectiveDisclosure
