-- Prove2me | Theorems.hex_56.hex_e6.Thm_AuctionDualityCert_lemma_10
-- name    : AuctionDualityCert.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:01.536019+00:00
-- url     : https://prove2.me/theorems/56e6ad9f-b9cc-5270-a0a2-05237e9c7135
-- title:
--   Lemma 10 — the lifted kernel conserves flow in the sense of (23) (corrected: $V\to V_i$ in (23))
-- statement:
--   **Lemma 10 [Lifted $\lambda$ conserves flow].** For any value model, grid $\mathcal G_\Delta$ with discretization $D^{\mathcal G}$, and dual solution $\lambda^{\mathcal G}\ge0$ satisfying the discrete flow conservation (3), the lifted kernel $\lambda$ of Eqs. (24)–(25) is a dual kernel (Definition 8) and satisfies the continuous flow conservation (23) for all bidders.
--
--   Differences from the source:
--   - generalization: the lifted kernel satisfies (23) → it is also a dual kernel in the sense of Definition 8 (finite measures on $V_i\cup\{\varnothing\}$, measurable in $v_i$); reason: the page calls it a kernel without proof; the extra conjunct makes that explicit
--   - correction: Eq. (23): $\lambda_i^{v_{-i}}(v_i,V\cup\{\varnothing\})$ → $\lambda_i^{v_{-i}}(v_i,V_i\cup\{\varnothing\})$; reason: notation: the kernel is a measure on $V_i\cup\{\varnothing\}$ (Definition 8) and the proofs of Lemmas 10, 11 use $V_i$; no instance is excluded
--   - encoding: the pointwise a.e. identity (23) with the inflow density $\int_{V_i}\lambda(u_i,dv_i)du_i$; a.e. $v_{-i}$ → equality of measures on $V_i$ (outflow density, $f$-density plus inflow measure); a.e. profile $v\in V$; reason: an a.e. identity of densities is the equality of the measures they define; the condition does not depend on $v_i$
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: $R_\Delta(v)_{ij}=\Delta\lceil v_{ij}/\Delta\rceil$ (maps $0$ to the non-grid value $0$) → ceiling floored at $1$, so $0\mapsto\Delta$; reason: changes $R_\Delta$ only on a Lebesgue-null set
--   - encoding: $t_i'\in\mathcal G$ in (24); $s_i$ defined a.e. → $t_i'\in\mathrm{supp}(D^{\mathcal G}_i)$; kernel $0$ where $R(v)$ is a zero-mass grid point; reason: the LP has no variables at zero-mass grid points; there $f=0$ a.e.
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Lemma 10, p. 11

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_ec.hex_77.Def_AuctionDualityCert_LiftedKernel

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Lemma 10 [Lifted λ conserves flow]** (arXiv:2606.10112v1, Lemma 10, p. 11): for any value model
(general densities), any grid `G_Δ` (`Δ = v_max/ρ`) with discretization `D^G`, and any dual solution
`λ^G ≥ 0` satisfying the discrete flow conservation (3), the lifted kernel `λ` of Definition 9
(Eqs. (24)–(25)) is a dual kernel (Definition 8) and satisfies the continuous flow conservation (23) for
all bidders. -/
theorem lemma_10 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (E : FiniteSetting n m) (hE : IsDiscretization M ρ E)
    (lamG : DualVar E) (hnn : ∀ i v w, 0 ≤ lamG i v w) (hFC : FlowConservation E lamG) :
    IsDualKernel M (liftedKernel M ρ E lamG) ∧ FlowConserves M (liftedKernel M ρ E lamG) := by sorry

end AuctionDualityCert
