-- Prove2me | Theorems.hex_aa.hex_44.Thm_BertsekasShreve_BorelFinite_J_eq_condCost
-- name    : BertsekasShreve.BorelFinite.J_eq_condCost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:19:17.527415+00:00
-- url     : https://prove2.me/theorems/aa4489ba-1b8e-42fd-be3f-f1e2a25cab8d
-- title:
--   The $K$-stage cost equals the stage-by-stage iterated conditional cost (Eq. (4)–(5) of Chapter 8)
-- statement:
--   Let $(S,C,U,W,p,f,\alpha,g,N)$ be a finite horizon Borel model satisfying (F⁺) or (F⁻), let $\pi\in\Pi'$ be any policy (history-dependent and randomized, with universally measurable kernels $\mu_k$), and let $K\le N$. For every initial state $x\in S$,
--   $$
--   J_{K,\pi}(x)=V_K^\pi(x),
--   $$
--   where $J_{K,\pi}(x)=\int\big[\sum_{k=0}^{K-1}\alpha^k g(x_k,u_k)\big]\,dr_N(\pi,p_x)$ is the $K$-stage cost (the integral of the stage sum against the path measure, Eq. (5) of Chapter 8) and $V_K^\pi(x)$ is the conditional cost obtained by integrating stage by stage,
--   $$
--   V_{j+1}^\pi(h_n)=\int_C\Big[\alpha^n g(x_n,u)+\int_S V_j^\pi(h_n,u,x')\,t(dx'\mid x_n,u)\Big]\,\mu_n(du\mid h_n),\qquad V_0^\pi=0,
--   $$
--   all integrals being extended integrals with $\infty-\infty=\infty$.
--
--   This is the extended-real Fubini theorem behind Eq. (4) of Chapter 8: under (F⁺) or (F⁻) the integral of the stage sum can be computed one stage at a time. It is the common step in the proofs of Lemma 8.1 and Proposition 8.2.
--
--   **Formalization Note** The right side is `condCost M π K 0 (x)`, defined in `Definitions.Def_BertsekasShreve_BorelFinite_CondCost`; histories of length $0$ are pairs `(Fin.elim0, x)`.
-- source:
--   D. P. Bertsekas and S. E. Shreve, Stochastic Optimal Control: The Discrete-Time Case (1978), Chapter 8, Eqs. (4)–(5) (p. 191) and the proof of Lemma 8.1 (p. 194)

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy
import Definitions.hex_bd.hex_76.Def_BertsekasShreve_BorelFinite_CondCost

namespace BertsekasShreve.BorelFinite

/-- Under (F⁺) or (F⁻), the `K`-stage cost of any policy is the iterated conditional cost:
`J_{K,π}(x) = condCost π K 0 (x)`. -/
theorem J_eq_condCost {S C W : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [Nonempty C]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [Nonempty W]
    (M : Model S C W)
    (hF : FPlus M ∨ FMinus M) (π : Policy M) (K : ℕ) (hKN : K ≤ M.N) (x : S) :
    J M K π x = condCost M π K 0 ((Fin.elim0, x) : Hist S C 0) := by sorry

end BertsekasShreve.BorelFinite
