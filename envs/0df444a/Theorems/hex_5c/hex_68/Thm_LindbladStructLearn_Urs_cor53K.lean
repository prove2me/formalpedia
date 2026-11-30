-- Prove2me | Theorems.hex_5c.hex_68.Thm_LindbladStructLearn_Urs_cor53K
-- name    : LindbladStructLearn.Urs.cor53K
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:35:50.719431+00:00
-- url     : https://prove2.me/theorems/5c689926-b8a9-50e3-9445-57c0401c750d
-- title:
--   Corrected Corollary 5.3: the Ursell error map is $B_1$-close to $A_k(x-\lambda)$
-- statement:
--   For $k$-local coefficient vectors $l,x$ indexed by the pairs $\bar P=(P_1,P_2)$ with $P_1\neq I$ and $|S_{\bar P}|\le k$, let
--   $$F^K_{\bar P}(x)=\frac{K_{\bar P}(x)-K_{\bar P}(l)}{t},$$
--   where $K_{\bar P}(y)$ is the rooted Ursell transform, over the support $S_{\bar P}$, of the local Fourier coefficients $U\mapsto E_{\bar P|_U}(y)$ of $e^{t\mathcal L_y}$ (it replaces $E_{\bar P}$ in the paper's error map $F$, eq. (5.2)).
--
--   **Theorem.** For every $k\ge1$ there is $C_0>0$, depending only on $k$, such that for all $n$, all $g,t>0$ with $tg\le C_0$, and all $l,x$ with $\|l\|_{B_1}\le g$ and $\|x\|_{B_1}\le2g$,
--   $$\big\|F^K(x)-A_k(x-l)\big\|_{B_1}\le\frac{tg}{C_0}\,\|x-l\|_{B_1}.$$
--
--   This is the statement the paper's Corollary 5.3 makes for $F$ itself, which fails for $F$ (products of separated terms at pair rows); the Ursell transform removes exactly these disconnected contributions, and the bound then follows from a connected-cluster expansion.
--
--   **Formalization Note** This lemma belongs to a corrected route to Theorem 1.1 (the paper's Lemma 4.1, Corollary 5.3 and Theorem 5.2 are false as stated, see the mission discussion). The vocabulary (`Lt`, `Lsum`, `Ef`, `urs`, `Kf`, `rpair`, `tsupp`, `Sep2`, `Rch`, `Anch`, the constants `uc`, `uD`, `uB`, `CG`, `uS`, `uL` and the error map `FK`) is defined in `Definitions.Def_LindbladStructLearn_Urs`; the Möbius weight `Wt` comes from `Definitions.Def_LindbladStructLearn_Learner18`.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Section 4 (Lemmas 4.1, 4.4, 4.7, eqs. (4.1)–(4.14)) and Section 5 (Theorem 5.2, Corollary 5.3, Algorithm 4); corrected via the rooted Ursell transform

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
theorem cor53K (k : ℕ) (hk : 1 ≤ k) : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (N : ℕ) (g t : ℝ), 0 < g → 0 < t →
    t * g ≤ C0 → ∀ l x : Idx N k → ℂ, b1Norm (ext l) ≤ g → b1Norm (ext x) ≤ 2 * g →
    b1Norm (ext (FK N k t l x - (Amat N k).mulVec (x - l))) ≤ (t * g / C0) * b1Norm (ext (x - l)) := by sorry
end LindbladStructLearn.Urs
