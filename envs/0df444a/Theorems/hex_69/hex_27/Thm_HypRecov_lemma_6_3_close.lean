-- Prove2me | Theorems.hex_69.hex_27.Thm_HypRecov_lemma_6_3_close
-- name    : HypRecov.lemma_6_3_close
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:05.149924+00:00
-- url     : https://prove2.me/theorems/6927e03d-7fa2-5448-b7d5-c9af2dac5540
-- title:
--   Lemma 6.3 under close-separator saturation
-- statement:
--   This is a variant of Lemma 6.3 of Zhang–Chen–Shen in which the separator-saturation hypothesis is only required for *close* separators, namely the neighbourhoods $N_G(L)$ of the components $L$ of $G-N_G[x]$ for a vertex $x$. The paper's version requires saturation for all small minimal clique separators.
--
--   **Setting.** Let $H$ be a simple $r$-uniform hypergraph on $V=\{0,\dots,n-1\}$ with edge set $E$, where $r\ge 2$ and $k\ge 3$. Put $M=2^{\lceil\log_2 k\rceil-1}$. For $S\subseteq V$ let $\delta_H(S)$ be the set of edges meeting both $S$ and $V\setminus S$, and let $\mathrm{cut}_H(S)=|\delta_H(S)|$. A **small cut** is a set $S$ with $\mathrm{cut}_H(S)<k$.
--
--   Let $D\subseteq E$ be the set of deleted (recovered) edges and $J=H-D$ the residual hypergraph. Let $P_0$ be the base partition and $P$ the current partition, given by block labels. Assume:
--   1. $P$ coarsens $P_0$;
--   2. $P$ is *safe*: no small cut separates two vertices of the same block;
--   3. the state is *completion-terminal*: no residual edge qualifies for the completion rule (4) at threshold $M$.
--
--   Let $G$ be the block graph of $J$ and $P$. Its vertex set is $V$; two distinct vertices are adjacent when they lie in the same current block or some residual edge contains both. Write $N_G(L)$ for the open neighbourhood of a vertex set $L$ and $N_G[x]=\{x\}\cup N_G(\{x\})$ for the closed neighbourhood of a vertex $x$. A *minimal clique separator* is a clique $R$ of $G$ such that $G-R$ has two distinct components $L_1,L_2$ with $N_G(L_1)=N_G(L_2)=R$.
--
--   **Close-separator saturation.** Assume that for every vertex $x$ and every component $L$ of $G-N_G[x]$, if
--   $$R=N_G(L)\ne\emptyset,\qquad |R|<r,\qquad R \text{ is a minimal clique separator of } G,$$
--   then $R$ lies inside a single current block of $P$.
--
--   **Conclusion.** For every small cut $S$ with $\delta_J(S)\neq\emptyset$ there are a current block $B$ and a component $C$ of $G-B$ such that
--   $$\emptyset\neq\delta_J(C)\subseteq\delta_J(S).$$
--
--   The conclusion is the same as in Lemma 6.3, under a weaker hypothesis. A decoder therefore does not have to enumerate all minimal clique separators, which the paper does with the MCS-M machinery of Appendix H. It is enough to scan the at most $n^2$ candidates $N_G(L)$, where $L$ ranges over the components of $G-N_G[x]$ and $x$ over the vertices, and to merge the blocks of those that are small minimal clique separators. This weaker saturation still guarantees that deleting each current block in turn and querying the resulting components exposes part of the residual boundary of every surviving small cut.
--
--   **Formalization Note.** The setting and conclusion are those of `HypRecov.lemma_6_3`: the block $B$ is the block of some vertex $u$, and quantities read from the cache are their true residual values. Only the saturation hypothesis `hsat` changes, as described above.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 submission, §6, Lemma 6.3 (p.15) and Appendix H; variant

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_ba.hex_f1.Def_HypRecov_Safe
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_90.hex_7a.Def_HypRecov_IsCompOf

namespace HypRecov

/-- **Lemma 6.3 under close-separator saturation.** Variant of Lemma 6.3 of Zhang, Chen, Shen,
*Hypergraph Recovery from Anonymous Projection Streams*, STOC 2027 submission, §6, p.15, in which the
saturation hypothesis is only required for the *close* separators `N_G(L)`, `L` a component of
`G − N_G[x]` for a vertex `x` (instead of all small minimal clique separators, which the paper
enumerates via Appendix H). Same setting and conclusion as `HypRecov.lemma_6_3`. -/
theorem lemma_6_3_close {n : ℕ} (E D : Finset (Finset (Fin n))) (r k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (hD : D ⊆ E) (P₀ P : Fin n → Fin n) (hco : Coarsens P₀ P)
    (hP : Safe E k P) (hterm : CompletionTerminal r (E \ D) P₀ P (Mpow k))
    (hsat : ∀ (x : Fin n) (L : Finset (Fin n)),
      IsCompOf (blockGraph (E \ D) P) (insert x (nbhd (blockGraph (E \ D) P) {x})) L →
      (nbhd (blockGraph (E \ D) P) L).Nonempty → (nbhd (blockGraph (E \ D) P) L).card < r →
      IsMinCliqueSep (blockGraph (E \ D) P) (nbhd (blockGraph (E \ D) P) L) →
      ∃ b : Fin n, ∀ v ∈ nbhd (blockGraph (E \ D) P) L, P v = b)
    (S : Finset (Fin n)) (hS : cut E S < k) (hF : (bdry (E \ D) S).Nonempty) :
    ∃ (u : Fin n) (C : Finset (Fin n)),
      IsCompOf (blockGraph (E \ D) P) (Finset.univ.filter (fun v => P v = P u)) C ∧
        (bdry (E \ D) C).Nonempty ∧ bdry (E \ D) C ⊆ bdry (E \ D) S := by sorry

end HypRecov
