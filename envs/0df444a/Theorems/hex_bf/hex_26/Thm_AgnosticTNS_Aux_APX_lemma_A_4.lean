-- Prove2me | Theorems.hex_bf.hex_26.Thm_AgnosticTNS_Aux_APX_lemma_A_4
-- name    : AgnosticTNS.Aux.APX.lemma_A_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:27.425222+00:00
-- url     : https://prove2.me/theorems/bf264513-be7b-5ec8-8f2d-acfb85cf2bbf
-- title:
--   Lemma A.4: residual-subsystem invariant of the TTN learner
-- statement:
--   This is the residual-subsystem invariant of the TTN learner.
--
--   Let $T$ be a tree on the vertex set $[n]$, rooted at a vertex $r$. Let $d\ge2$, $\chi\ge1$, and $\kappa=\max\{1,\lceil\log_d\chi\rceil\}$. For a vertex $u$, let $V_u$ be the vertex set of the rooted subtree $T_u$, consisting of the vertices whose path to $r$ passes through $u$, and let $\mathrm{ch}(u)$ be the set of children of $u$. Algorithm 6 (LearnTTN) processes the vertices from the leaves to the root. When it processes $u$, it forms
--   $$
--   M_u=\{u\}\cup\bigcup_{v\in\mathrm{ch}(u)}R_v .
--   $$
--   If $|M_u|\le\kappa$ it sets $R_u=M_u$. Otherwise it chooses $R_u\subseteq M_u$ with $u\in R_u$ and $|R_u|=\kappa$. It then picks a unitary $\tilde U_u$ on $M_u$ that maps the span of the $\chi$ leading eigenvectors of the tomography estimate $\hat\sigma_u$ into $|0\rangle_{Q_u}\otimes\mathcal H_{R_u}$, and projects $Q_u=M_u\setminus R_u$ onto $|0\rangle$. Equivalently, it is Algorithm 1 run along the learning sequence whose steps are the vertices in a leaves-to-root order, with $S_u=V_u$, $F_u=\{u\}$, $I_u=\mathrm{ch}(u)$, residual size $\kappa$ and retained rank $\chi$.
--
--   **Lemma A.4.** For every admissible run the following hold.
--
--   1. For every vertex $u$: $R_u\subseteq V_u$ and $|R_u|\le\kappa$.
--   2. Every qudit of $V_u\setminus R_u$ has been projected onto $|0\rangle$ by the time $u$ is processed. That is, it lies in $Q_w$ for some nontrivial step $w$ performed no later than $u$.
--   3. The projected sets $Q_u=M_u\setminus R_u$ of different steps are pairwise disjoint.
--   4. There are at most $n-1$ nontrivial disentangling steps ($|M_u|>\kappa$).
--   5. Every active subsystem satisfies
--   $$
--   |M_u|\le1+|\mathrm{ch}(u)|\,\kappa\qquad\text{(A.48)},
--   $$
--   hence $|M_u|\le1+b\kappa$ with $b=\max_u|\mathrm{ch}(u)|$ (A.46).
--
--   These invariants control the size of every tomography call and the number of calls in the copy-complexity bound for TTN tomography (Theorem 4.10). They also give the structure $K_c=P_{Q_c}U_{\le c}$ used in Proposition A.6.
--
--   **Formalization Note** Steps are indexed by `Fin Ls.L`. The bijection `σ : Fin Ls.L ≃ Fin n` sends a step to the vertex it processes. The learning sequence is pinned down by `hF` ($F_u=\{u\}$), `hS` ($v\in S_u$ iff every walk from $v$ to $r$ visits $u$, i.e. $S_u=V_u$) and `hI` (the children of $u$ are the neighbours $v$ of $u$ with $v\in V_u$). The run is any `Run` with `Run.IsValid (fun _ => κ) (fun _ => χ)` that keeps $u\in R_u$ at compressing steps (`hR`). Any leaves-to-root processing order and any root are allowed, which includes the depth order and the degree-one root chosen in Algorithm 6. Item 2 is the combinatorial content of the paper's second item: membership in a projected set $Q_w$ of a step $w\le u$. The final remark on $b\le\Delta(T)-1$ is not part of this statement.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.2, Eq. (A.41), Algorithm 6 (LearnTTN, p.72), Lemma A.4, Eqs. (A.45)-(A.48), pp.71-73

import Mathlib
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
open Matrix

namespace AgnosticTNS.Aux.APX

theorem lemma_A_4 {n d : ℕ} (χ : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (r : Fin n)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n) (σ : Fin Ls.L ≃ Fin n)
    (hF : ∀ i, Ls.F i = {σ i})
    (hS : ∀ i v, v ∈ Ls.S i ↔ ∀ w : T.Walk v r, σ i ∈ w.support)
    (hI : ∀ i j, j ∈ Ls.I i ↔ T.Adj (σ i) (σ j) ∧ ∀ w : T.Walk (σ j) r, σ i ∈ w.support)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card → σ i ∈ run.R i) :
    (∀ i, run.R i ⊆ Ls.S i ∧ (run.R i).card ≤ κ) ∧
    (∀ i x, x ∈ Ls.S i → x ∉ run.R i →
      ∃ k, k ≤ i ∧ κ < (Mset Ls run.R k).card ∧ x ∈ Mset Ls run.R k \ run.R k) ∧
    (∀ i j, i ≠ j → Disjoint (Mset Ls run.R i \ run.R i) (Mset Ls run.R j \ run.R j)) ∧
    (Finset.univ.filter fun i => κ < (Mset Ls run.R i).card).card ≤ n - 1 ∧
    (∀ i, (Mset Ls run.R i).card ≤ 1 + (Ls.I i).card * κ) := by sorry

end AgnosticTNS.Aux.APX
