-- Prove2me | Theorems.hex_a4.hex_4b.Thm_FourBlockIP_FPT_Supplement_fm_instance_correct
-- name    : FourBlockIP.FPT.Supplement.fm_instance_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:16:26.880049+00:00
-- url     : https://prove2.me/theorems/a44b9200-7067-511c-89f0-061f07cbcf6b
-- title:
--   Max-Min Fair Matching with size constraints is a 4-block IP with $n=|\mathcal C|$, $p=2k$, $r=k$, $s=2^k+k$, $t=k2^{k-1}+k$, $\Delta=1$ (Koutecký–Lassota–Ligthart, Theorem 13)
-- statement:
--   Let $I$ be an instance of Max-Min Fair Matching with size constraints: a bipartite graph $G=(U\,\dot\cup\,V,E)$ with $|V|=k$, a colouring $\operatorname{col}:U\to\mathcal C$, a tolerance $\ell\ge0$ and size bounds $q^-,q^+$. Let $\mathcal P(I)$ be the 4-block integer program (15)–(17) of the source, with one block per colour and blocks
--
--   $$A_0=\begin{bmatrix}O&-I\end{bmatrix},\quad B_c=\begin{bmatrix}Q&O\end{bmatrix},\quad C_c=\begin{bmatrix}O&O\\-I&O\end{bmatrix},\quad D_c=\begin{bmatrix}W&O\\Q&-I\end{bmatrix}.$$
--
--   Then:
--
--   1. $\mathcal P(I)$ has $n=|\mathcal C|$ blocks, $p=2k$ global variables, $r=k$ global constraints, $s=2^k+k$ local constraints and $t=k2^{k-1}+k$ local variables per block, and all coefficients of the blocks $B_c$ and $D_c$ have absolute value at most $\Delta=1$;
--   2. $\mathcal P(I)$ has an integral feasible point if and only if $I$ is a yes-instance, i.e. there is a left-perfect many-to-one matching $M$ with
--   $$\max_{c\in\mathcal C}|M(v)_c|-\min_{c\in\mathcal C}|M(v)_c|\le\ell\quad\text{and}\quad q^-\le|M(v)|\le q^+\qquad(v\in V).$$
--
--   Together with Theorem 2 (zero objective), this is the reduction behind Theorem 13: all block dimensions depend on $k$ only, $\Delta=1$, and the box width is at most $|U|$.
--
--   **Formalization Note** $\mathcal P(I)$ is the published definition `fmInstance I` (Definition `FourBlockIP_FPT_Supplement_FairMatchingIP`), feasibility is the mission's `FourBlockIP.FPT.Feasible`, and the matching side is `FairMatchingInstance.IsYes`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Appendix B, pp. 20–21: the 4-block formulation (15)–(17) with A0=[O −I], B_c=[Q O], C_c=[[O O],[−I O]], D_c=[[W O],[Q −I]], and the proof of Theorem 13: 'it is feasible if and only if there is an ℓ-fair matching M with q⁻ ≤ |M(v)| ≤ q⁺ for all v ∈ V ... the IP is a 4-block IP with n=|C|, p=2k, r=k, s=2^k+k, t=k2^{k−1}+k, and Δ=1'.

import Mathlib
import Definitions.hex_a4.hex_0c.Def_FourBlockIP_FPT_Supplement_FairMatchingIP

namespace FourBlockIP.FPT.Supplement

theorem fm_instance_correct (I : FairMatchingInstance) :
    (fmInstance I).n = I.nC ∧ (fmInstance I).p = 2 * I.k ∧ (fmInstance I).r = I.k ∧
      (fmInstance I).s = 2 ^ I.k + I.k ∧ (fmInstance I).t = I.k * 2 ^ (I.k - 1) + I.k ∧
      (fmInstance I).delta = 1 ∧
      ((∃ x, FourBlockIP.FPT.Feasible (fmInstance I) x) ↔ I.IsYes) := by sorry

end FourBlockIP.FPT.Supplement
