-- Prove2me | Theorems.hex_7e.hex_5d.Thm_AuctionDualityCert_lemma_5
-- name    : AuctionDualityCert.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:33.022688+00:00
-- url     : https://prove2.me/theorems/7e5d96f2-072a-54d4-9e62-7585adffdca2
-- title:
--   Lemma 5 — the lifted dual $\lambda^F$ conserves flow for $D^F$
-- statement:
--   **Lemma 5 [Fine flow conservation].** Let $D$ be uniform on $V$, $\mathcal G^C=\mathcal G_\Delta$ a coarse grid ($\Delta=v_{\max}/\rho$) and $\mathcal G^F$ its $K$-fold refinement ($K\ge2$), with discretizations $D^C,D^F$. For every flow-conserving $\lambda^C\ge0$ on $\mathcal G^C$, the $\lambda^F$ defined in Eqs. (10)–(11) satisfies flow conservation for $D^F$: for every $i$, fine $v_{-i}$ and $a_i\in\mathrm{supp}(D^F_i)$, $\sum_{b_i\in\mathrm{supp}(D^F_i)\cup\{\varnothing\}}\lambda_i^{F,v_{-i}}(a_i,b_i)=f^F(a_i,v_{-i})+\sum_{b_i\in\mathrm{supp}(D^F_i)}\lambda_i^{F,v_{-i}}(b_i,a_i)$.
--
--   Differences from the source:
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: the $K$-refined grid $\mathcal G_{\Delta/K}$ → the grid with $\rho_F=K\rho$; reason: $\Delta/K=v_{\max}/(K\rho)$
--   - encoding: cousins: same index $k$ (Definition 4) → same offset $R(v)-v$ from the parent; reason: the offset $\delta^{(k)}$ determines $k$
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Lemma 5, p. 9

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_85.hex_a9.Def_AuctionDualityCert_Lift

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Lemma 5 [Fine flow conservation]** (arXiv:2606.10112v1, Lemma 5, p. 9): let `D` be uniform on
`V`, `G^C = G_Δ` (`Δ = v_max/ρ`) and `G^F` its `K`-fold refinement (`K ≥ 2`), with discretizations
`D^C`, `D^F`. For every flow-conserving dual solution `λ^C ≥ 0` on the coarse grid, the lift `λ^F` of
Eqs. (10)–(11) satisfies flow conservation for `D^F`: for every `i`, fine `v_{-i}` and
`a_i ∈ supp(D^F_i)`, `∑_{b_i ∈ supp(D^F_i) ∪ {∅}} λ_i^{F,v_{-i}}(a_i, b_i) = f^F(a_i, v_{-i}) + ∑_{b_i} λ_i^{F,v_{-i}}(b_i, a_i)`.

**Formalization Note** The fine grid is `G_{Δ/K}`, i.e. `ρ_F = Kρ`. -/
theorem lemma_5 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ K : ℕ) (hρ : 1 ≤ ρ) (hK : 2 ≤ K) (EC EF : FiniteSetting n m)
    (hEC : IsDiscretization M ρ EC) (hEF : IsDiscretization M (K * ρ) EF)
    (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) (hFC : FlowConservation EC lamC) :
    FlowConservation EF (liftDual (M.vmax / ρ) K lamC) := by sorry

end AuctionDualityCert
