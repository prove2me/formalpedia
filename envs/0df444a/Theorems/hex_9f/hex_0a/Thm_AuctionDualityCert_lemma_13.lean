-- Prove2me | Theorems.hex_9f.hex_0a.Thm_AuctionDualityCert_lemma_13
-- name    : AuctionDualityCert.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:31.849796+00:00
-- url     : https://prove2.me/theorems/9f0ac993-4bec-56f4-9d38-bab429b0802c
-- title:
--   Lemma 13 — lifted virtual value $\le$ coarse virtual value $+\Delta\alpha_i(t)$ (corrected: $\alpha_i(t)\ge0$)
-- statement:
--   **Lemma 13.** In the setting of Eq. (34), for almost every $v\in V$ (with $f(v)>0$) and $t=R(v)$, for every bidder $i$ and item $j$, $\Phi^\lambda_{ij}(v)\le\Phi^{\lambda^{\mathcal G}}_{ij}(t)+\Delta\,\alpha_i(t)$ (35), where $\Delta$ is the mesh size and $\alpha_i(t)=\frac1{f^{\mathcal G}(t)}\sum_{t_i'}\lambda_i^{\mathcal G,t_{-i}}(t_i',t_i)\ge0$ is the normalized incoming-flow ratio.
--
--   Differences from the source:
--   - correction: $\alpha_i(t)=\dots>0$ → $\alpha_i(t)\ge0$; reason: false when $t$ receives no type-to-type flow (e.g. $\lambda^{\mathcal G}(t,\varnothing)=f^{\mathcal G}(t)$ and no other edges, where $\alpha_i(t)=0$); the proof of Theorem 14 uses "$\Delta\alpha_i(t)\ge0$" (p. 15); (35) is unaffected
--   - encoding: $\Phi^\lambda$ of Eq. (26), defined for a.e. $v$ with $f(v)>0$ → any jointly measurable version `Phi` (`IsVirtualValue`), asserted at a.e. $v$ with $f(v)>0$; reason: the density in (26) is defined only almost everywhere and $\Phi^\lambda$ only where $f>0$
--   - encoding: $t=R(v)$ → every discrete type profile $t$ with $t_k=R(v_k)$ for all $k$; reason: at a.e. $v$ with $f(v)>0$ such $t$ exists
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: $R_\Delta(v)_{ij}=\Delta\lceil v_{ij}/\Delta\rceil$ (maps $0$ to the non-grid value $0$) → ceiling floored at $1$, so $0\mapsto\Delta$; reason: changes $R_\Delta$ only on a Lebesgue-null set
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Lemma 13, Eq. (35), p. 14

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_ec.hex_77.Def_AuctionDualityCert_LiftedKernel

open MeasureTheory

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Lemma 13** (arXiv:2606.10112v1, Lemma 13, p. 14; corrected: `α_i(t) ≥ 0`): in the setting of
Eq. (34) (any value model, grid `G_Δ`, flow-conserving `λ^G ≥ 0`, lifted kernel of Definition 9), for
almost every `v ∈ V` and `t = R(v)`, for every bidder `i` and item `j`,
`Φ^λ_ij(v) ≤ Φ^{λ^G}_ij(t) + Δ·α_i(t)` (35), where `α_i(t) = (1/f^G(t)) ∑_{t_i'} λ_i^{G,t_{-i}}(t_i', t_i) ≥ 0`
is the normalized incoming-flow ratio.

**Formalization Note** The page prints `α_i(t) > 0`, which fails when `t` receives no type-to-type
flow; the proof of Theorem 14 uses `α_i(t) ≥ 0`, stated here. `Phi` is any version of `Φ^λ`, defined
where `f(v) > 0`. -/
theorem lemma_13 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (E : FiniteSetting n m) (hE : IsDiscretization M ρ E)
    (lamG : DualVar E) (hnn : ∀ i v w, 0 ≤ lamG i v w) (hFC : FlowConservation E lamG)
    (Phi : (Fin n → Fin m → ℝ) → Fin n → Fin m → ℝ)
    (hPhi : IsVirtualValue M (liftedKernel M ρ E lamG) Phi) :
    ∀ᵐ v ∂(volume.restrict (profileSpace n m M.vmax)), 0 < jointDensity M v →
      ∀ t : (k : Fin n) → E.S k, (∀ k, (t k : Fin m → ℝ) = roundVec (M.vmax / ρ) (v k)) →
        ∀ i j, Phi v i j ≤ virtualValue E lamG t i j + M.vmax / ρ * inflowRatio E lamG t i ∧
          0 ≤ inflowRatio E lamG t i := by sorry

end AuctionDualityCert
