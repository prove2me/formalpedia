-- Prove2me | Theorems.hex_c7.hex_de.Thm_CommutativeRankNC_Approximation_Aux_SIG_signWeight_unbiased
-- name    : CommutativeRankNC.Approximation.Aux.SIG_signWeight_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:05.10014+00:00
-- url     : https://prove2.me/theorems/c7de80b2-1c86-595e-916c-e2454bd18d46
-- title:
--   The seed law of the sign family is $t$-wise unbiased for every $m$
-- statement:
--   This is Theorem 2.4 specialised to the evaluation points $\alpha_i=i$, extended to every number of coordinates $m$, including the footnote cases $m\le1$ of the construction.
--
--   Let $r=\lceil\log_2\max(2,m)\rceil$, $q=2^r$, and let $\mathbb F_q=\mathbb F_2[z]/(f)$ where $f$ is the first irreducible polynomial found by trial division. For a seed $a=(a_0,\dots,a_{t-1})\in\mathbb F_q^t$ put $p_a(Z)=\sum_{j<t}a_jZ^j$ and define the sign vector $\epsilon(a)\in\{\pm1\}^m$ by
--   $$\epsilon_i(a)=(-1)^{\mathrm{Tr}(p_a(i))},\qquad i=0,\dots,m-1,$$
--   where the point $i$ is the field element with binary code $i$ (note $m\le q$). Let $P$ be the law of $\epsilon(a)$ for a uniformly random seed, with multiplicities retained. Then for every $t\ge1$, $P$ is a probability law and $t$-wise unbiased: for every $s\le t$, distinct coordinates $i_1,\dots,i_s$ and signs $\delta_1,\dots,\delta_s$,
--   $$P\bigl[\epsilon_{i_1}=\delta_1,\dots,\epsilon_{i_s}=\delta_s\bigr]=2^{-s}.$$
--
--   This is the form of the sign family used by Theorem 3.5 and by the direction family of Lemma 5.1, which apply it for arbitrary $m$.
--
--   **Formalization Note** Signs are booleans (`true` means $-1$); the law is `signWeight m t`, the uniform pushforward over the $q^t$ seed codes.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Theorem 2.4 p.11 and Corollary 2.5 p.11 (with footnote 3 p.9 for m ≤ 1), §2.2 pp.9–11

import Definitions.hex_ce.hex_8a.Def_CommutativeRankNC_Approximation_Signs

namespace CommutativeRankNC.Approximation

theorem Aux.SIG_signWeight_unbiased (m t : ℕ) (ht : 0 < t) :
    TWiseUnbiased t (signWeight m t) := by sorry

end CommutativeRankNC.Approximation
