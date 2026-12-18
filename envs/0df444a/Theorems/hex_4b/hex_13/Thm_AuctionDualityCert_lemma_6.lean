-- Prove2me | Theorems.hex_4b.hex_13.Thm_AuctionDualityCert_lemma_6
-- name    : AuctionDualityCert.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:12.471421+00:00
-- url     : https://prove2.me/theorems/4b13bb35-132a-53ed-b94c-fca367328498
-- title:
--   Lemma 6 — fine virtual values are pointwise at most the coarse ones (with the identity (19))
-- statement:
--   **Lemma 6 [Virtual Value Pointwise Dominance].** In the setting of Lemma 5, with $\lambda^F$ defined in Eqs. (10)–(11), for every fine profile $v$ with parent $w=R(v)$, every bidder $i$ and item $j$: $\Phi^{\lambda^F}_{ij}(v)=\Phi^{\lambda^C}_{ij}(w)-(w_{ij}-v_{ij})$ (the identity (19) of the proof), and hence $\Phi^{\lambda^F}_{ij}(v)\le\Phi^{\lambda^C}_{ij}(w)$ (15).
--
--   Differences from the source:
--   - generalization: $\Phi^{\lambda^F}_{ij}(v_a^{(k)})\le\Phi^{\lambda^C}_{ij}(w_a)$ (15) → also the equality (19) $\Phi^{\lambda^F}_{ij}(v)=\Phi^{\lambda^C}_{ij}(w)-(w_{ij}-v_{ij})$; reason: the proof establishes (19); (15) is the second conjunct
--   - encoding: $v_a^{(k)}\in S(w_a)$ for coarse $w$ → a fine profile $v$ and the coarse profile $w$ with $w_k=R(v_k)$ for every bidder $k$; reason: the parent profile, given by its defining equations
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: the $K$-refined grid $\mathcal G_{\Delta/K}$ → the grid with $\rho_F=K\rho$; reason: $\Delta/K=v_{\max}/(K\rho)$
--   - encoding: cousins: same index $k$ (Definition 4) → same offset $R(v)-v$ from the parent; reason: the offset $\delta^{(k)}$ determines $k$
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Lemma 6, Eqs. (15), (19), pp. 9-10

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_85.hex_a9.Def_AuctionDualityCert_Lift

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Lemma 6 [Virtual Value Pointwise Dominance]** (arXiv:2606.10112v1, Lemma 6, p. 9, with the
identity (19) of its proof): in the setting of Lemma 5 (uniform `D`, coarse grid `G_Δ`, `K`-refinement,
flow-conserving `λ^C ≥ 0`, lift `λ^F` of Eqs. (10)–(11)), for every fine profile `v` with coarse parent
`w = R(v)`, every bidder `i` and item `j`,
`Φ^{λ^F}_ij(v) = Φ^{λ^C}_ij(w) − (w_ij − v_ij)` (19) and hence `Φ^{λ^F}_ij(v) ≤ Φ^{λ^C}_ij(w)` (15). -/
theorem lemma_6 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ K : ℕ) (hρ : 1 ≤ ρ) (hK : 2 ≤ K) (EC EF : FiniteSetting n m)
    (hEC : IsDiscretization M ρ EC) (hEF : IsDiscretization M (K * ρ) EF)
    (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) (hFC : FlowConservation EC lamC) :
    ∀ (v : (k : Fin n) → EF.S k) (w : (k : Fin n) → EC.S k),
      (∀ k, (w k : Fin m → ℝ) = roundVec (M.vmax / ρ) (v k : Fin m → ℝ)) →
        ∀ i j,
          virtualValue EF (liftDual (M.vmax / ρ) K lamC) v i j =
              virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - (v i : Fin m → ℝ) j) ∧
            virtualValue EF (liftDual (M.vmax / ρ) K lamC) v i j ≤ virtualValue EC lamC w i j := by sorry

end AuctionDualityCert
