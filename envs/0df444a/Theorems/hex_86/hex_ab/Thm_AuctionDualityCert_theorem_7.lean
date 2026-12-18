-- Prove2me | Theorems.hex_86.hex_ab.Thm_AuctionDualityCert_theorem_7
-- name    : AuctionDualityCert.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:03.608582+00:00
-- url     : https://prove2.me/theorems/86ab12a4-421a-56a8-82b8-89687c0e35e9
-- title:
--   Theorem 7 — revenue upper bound under refinement for the uniform distribution
-- statement:
--   **Theorem 7 [Revenue Upper Bound for the Uniform Distribution].** Let $D$ be uniform on $V$, $\mathcal G^C=\mathcal G_\Delta$ a coarse grid and $\mathcal G^F$ its $K$-fold refinement ($K\ge2$), with discretizations $D^C,D^F$, and $\mathrm{Rev}(D^{\mathcal G})$ the optimum of the discrete LP (2). Then (a) $\mathrm{Rev}(D^F)\le\mathrm{Rev}(D^C)$ (21); and (b) more specifically, for every flow-conserving $\lambda^C\ge0$ on $\mathcal G^C$ with lift $\lambda^F$ (Eqs. (10)–(11)), $\mathrm{Rev}(D^F)\le\mathbb E_{v\sim D^F}\big[\sum_j\max\{0,\max_i\Phi^{\lambda^F}_{ij}(v)\}\big]=\mathbb E_{w\sim D^C}\mathbb E_{v\sim S(w)}\big[\sum_j\max\{0,\max_i(\Phi^{\lambda^C}_{ij}(w)-(w_{ij}-v_{ij}))\}\big]$, where $v\sim S(w)$ is uniform on the children of $w$.
--
--   Differences from the source:
--   - reading: Theorem 7 states (21) → (a) (21) and (b) the refined bound of the proof ("More specifically", p. 10); reason: the proof of Theorem 12 cites the refined bound as Theorem 7
--   - encoding: $\mathbb E_{v\sim S(w)}$ → the uniform average over $S(w)$ (`childAvg`); reason: under uniform $D$, $f^F(v)/f^C(w)=1/K^{mn}=1/|S(w)|$
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: the $K$-refined grid $\mathcal G_{\Delta/K}$ → the grid with $\rho_F=K\rho$; reason: $\Delta/K=v_{\max}/(K\rho)$
--   - encoding: cousins: same index $k$ (Definition 4) → same offset $R(v)-v$ from the parent; reason: the offset $\delta^{(k)}$ determines $k$
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Theorem 7, Eq. (21), p. 10, and its proof, p. 10

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_85.hex_a9.Def_AuctionDualityCert_Lift

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Theorem 7 [Revenue Upper Bound for the Uniform Distribution]** (arXiv:2606.10112v1, Theorem 7,
Eq. (21), p. 10, with the refined bound of its proof, p. 10): let `D` be uniform on `V`, `G^C = G_Δ`
(`Δ = v_max/ρ`) a coarse grid and `G^F` its `K`-fold refinement (`K ≥ 2`), with discretizations
`D^C`, `D^F`. Then (a) `Rev(D^F) ≤ Rev(D^C)` (21); and (b) for every flow-conserving `λ^C ≥ 0` on
`G^C`, with `λ^F` its lift (Eqs. (10)–(11)),
`Rev(D^F) ≤ E_{v∼D^F}[∑_j max{0, max_i Φ^{λ^F}_ij(v)}] = E_{w∼D^C} E_{v∼S(w)}[∑_j max{0, max_i (Φ^{λ^C}_ij(w) − (w_ij − v_ij))}]`.

**Formalization Note** `Rev(D^G)` is the optimum of the LP (2) (`discreteRev`); `E_{v∼S(w)}` is the
uniform average over the children `S(w)` of `w` (the conditional law of `D^F` on `S(w)` under uniform
`D`). -/
theorem theorem_7 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ K : ℕ) (hρ : 1 ≤ ρ) (hK : 2 ≤ K) (EC EF : FiniteSetting n m)
    (hEC : IsDiscretization M ρ EC) (hEF : IsDiscretization M (K * ρ) EF) :
    discreteRev EF ≤ discreteRev EC ∧
      ∀ lamC : DualVar EC, (∀ i v w, 0 ≤ lamC i v w) → FlowConservation EC lamC →
        discreteRev EF ≤ dualObjective EF (liftDual (M.vmax / ρ) K lamC) ∧
          dualObjective EF (liftDual (M.vmax / ρ) K lamC) =
            ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
              childAvg EF (M.vmax / ρ) (fun k => (w k : Fin m → ℝ))
                (fun v => posMaxSum fun i j =>
                  virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) := by sorry

end AuctionDualityCert
