-- Prove2me | Theorems.hex_97.hex_5f.Thm_AuctionDualityCert_eq_5_6
-- name    : AuctionDualityCert.eq_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:22.582596+00:00
-- url     : https://prove2.me/theorems/975feb9a-b120-5dfe-bd13-e627068af7a3
-- title:
--   Eq. (5)-(6) — $\mathrm{Rev}(D^{\mathcal G})$ is the minimum of the dual objective over flow-conserving $\lambda$
-- statement:
--   **Dual representation (Eq. (5)–(6)).** $\mathrm{Rev}(D^{\mathcal G})=\min_{\lambda\text{ flow-conserving}}\mathbb E_{v\sim D^{\mathcal G}}\big[\max_{x\in P(D^{\mathcal G})}\sum_i\sum_j x_{ij}(v)\Phi^\lambda_{ij}(v)\big]$ (5), where the minimum over flow-conserving $\lambda\ge0$ is attained; and for every fixed $(\lambda,v)$, $\max_{x\in P(D^{\mathcal G})}\sum_i\sum_j x_{ij}(v)\Phi^\lambda_{ij}(v)=\sum_j\max\{0,\max_i\Phi^\lambda_{ij}(v)\}$ (6).
--
--   Differences from the source:
--   - generalization: the discrete distribution $D^{\mathcal G}$ on $\mathrm{supp}(D^{\mathcal G})$ of a grid → every finite-support setting (positive PMF on finite type sets $S_i\subseteq\mathbb R^m$, independent bidders; the published `FiniteSetting`); reason: the result does not use the grid structure; the discretization $D^{\mathcal G}$ is one such setting
--   - generalization: (6) for flow-conserving $\lambda$ (where $\Phi^\lambda$ is defined) → (6) for every $\lambda$; reason: the formula (4) makes sense for every $\lambda$ and (6) uses only that $\Phi^\lambda(v)$ is a real matrix
--   - encoding: (5) with the inner maximum of (6) → (5) with the inner maximum replaced by its value from (6) (`dualObjective`), and `IsLeast` for an attained minimum; reason: (6) is stated as the second conjunct
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 2, Eqs. (5)-(6), p. 6

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Eq. (5)–(6), dual representation** (arXiv:2606.10112v1, Section 2, Eqs. (5)–(6), p. 6).
(5): `Rev(D^G) = min_{λ flow-conserving} E_{v∼D^G}[max_{x ∈ P(D^G)} ∑_i ∑_j x_ij(v) Φ^λ_ij(v)]`, the
minimum over flow-conserving `λ ≥ 0` being attained; (6): for every fixed `(λ, v)`,
`max_{x ∈ P(D^G)} ∑_i ∑_j x_ij(v) Φ^λ_ij(v) = ∑_j max{0, max_i Φ^λ_ij(v)}`.

**Formalization Note** By (6) the inner maximum of (5) is `posMaxSum`, so (5) is stated with the dual
objective `dualObjective E λ = ∑_v f^G(v) ∑_j (max_i Φ^λ_ij(v))_+`; `IsLeast` says the minimum is
attained and equals the LP optimum `Rev(D^G)`. Stated for every finite-support setting `E` (the
discretization `D^G` is one); (6) is stated for every `λ` (the formula of `Φ^λ` makes sense for all). -/
theorem eq_5_6 {n m : ℕ} (E : FiniteSetting n m) :
    IsLeast {r | ∃ lam : DualVar E, (∀ i v w, 0 ≤ lam i v w) ∧ FlowConservation E lam ∧
        dualObjective E lam = r} (discreteRev E) ∧
      ∀ (lam : DualVar E) (v : (k : Fin n) → E.S k),
        IsGreatest {r | ∃ sol : LPSolution E, InP E sol ∧
            r = ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j}
          (posMaxSum fun i j => virtualValue E lam v i j) := by sorry

end AuctionDualityCert
