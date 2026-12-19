-- Prove2me | Theorems.hex_4a.hex_18.Thm_SelDisclosure_outcome_continuous_v2
-- name    : SelDisclosure.outcome_continuous_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:27.19459+00:00
-- url     : https://prove2.me/theorems/4a180bb7-2f4c-599a-a121-06aa87abfa57
-- title:
--   Every imitation equilibrium outcome $\hat u_j$ is continuous on $(0,1]$
-- statement:
--   Let $\mathcal G$ be a disclosure game in the main-text model: states $\theta_1\le\dots\le\theta_J$ with prior $\beta_0$, outcome distributions $f_1,\dots,f_J$ on a finite set $\mathcal D$, and a state-independent data-mass density $g$ that is continuous on $[0,1]$, vanishes at $1$ and is infinitely left-differentiable. Assume the game is regular: $\beta_0(\theta_j)>0$ for every $j$, the $f_j$ are pairwise distinct, and $g>0$ on $(0,1)$.
--
--   Let $(\sigma,\beta)$ be any imitation equilibrium (Definition 2.1, with clause (b) imposed on the types holding a positive mass of data), and let
--   $$\hat u_j(\mu)=\sup\{\mathbb E_{\beta(\cdot\mid m)}[\theta] : 0\le m\le \mu f_j\}$$
--   be its outcome at the complete dataset $\mu f_j$. Then for every state $j$ the function $\mu\mapsto\hat u_j(\mu)$ is continuous on $(0,1]$.
--
--   In the source this is part of Theorem 3: the imitation equilibrium outcome is essentially unique and has continuous, weakly increasing components $\hat u_j$. Stated for every imitation equilibrium, it is the ingredient that turns the almost-everywhere uniqueness given by the separation theorem (Theorem 4) into pointwise uniqueness of the outcome on $(0,1]$, as needed for Proposition 2 (sufficiency).
--
--   **Formalization Note.** Continuity is `ContinuousOn` on `Set.Ioc 0 1`, i.e. continuity at interior points and left-continuity at $\mu=1$. The value at $\mu=0$ is the posterior mean at the empty message, which an equilibrium does not determine, so it is excluded.
-- source:
--   Y. Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 3 (clause 1, with essential uniqueness), p. 14 (PDF 15); see also Theorem 15, p. 28 (PDF 29) and footnote 5, p. 5 (continuity from g(1)=0)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

theorem outcome_continuous_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β) (j : Fin J) :
    ContinuousOn (uhat G β j) (Set.Ioc 0 1) := by sorry

end SelDisclosure
