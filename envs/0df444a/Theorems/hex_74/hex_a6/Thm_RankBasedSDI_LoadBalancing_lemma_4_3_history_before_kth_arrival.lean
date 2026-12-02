-- Prove2me | Theorems.hex_74.hex_a6.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_history_before_kth_arrival
-- name    : RankBasedSDI.LoadBalancing.lemma_4_3_history_before_kth_arrival
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:47:41.413755+00:00
-- url     : https://prove2.me/theorems/74a678e0-641a-5ca2-bb49-d7f938cb16cd
-- title:
--   Lemma 4.3: the history before the $k$-th arrival does not involve $\theta_k$
-- statement:
--   This is the key measurability claim in the proof of Lemma 4.3 of Atar–Ichiba. The paper states it as: *"The history of the system up to $t^n(k)-$ … can be recovered from the tuple $\mathcal I^n$, $(E^n_i)$, $(A^n_0)$, $(Z^n_i(j))$ and finally $(\theta^n_j, j\le k-1)$."*
--
--   Fix the $n$-th load-balancing system, a server $i\in[N]$, an index $k\ge1$, times $s,t\ge0$ and a rank $r$. Let $t^n(k)=\inf\{t\ge0: A^n_0(t)\ge k\}$ be the $k$-th arrival epoch of the load-balancing stream, and let $\mathcal R^n_i(t^n(k)-)$ be the rank of server $i$ in the queue-length vector just before that arrival. Put
--
--   $$
--   \mathcal Q^n_k=\sigma\Big\{\mathcal I^n,\ (E^n_j)_{j\in[N]},\ (Z^n_j(m))_{j\in[N],m\ge1},\ A^n_0,\ \theta^n_1,\dots,\theta^n_{k-1}\Big\}.
--   $$
--
--   **Claim.** For every $B\in\mathcal F^n_s$, the event
--
--   $$
--   B\cap\{A^n_0(s)<k\le A^n_0(t)\}\cap\{\mathcal R^n_i(t^n(k)-)=r\}
--   $$
--
--   coincides, up to a $\mathbb P$-null set, with an event of $\mathcal Q^n_k$.
--
--   On $\{A^n_0(s)<k\}$ the history up to time $s$ uses only the routing marks $\theta^n_j$ with $j\le A^n_0(s)<k$. The state just before $t^n(k)$ uses only $\theta^n_j$ with $j<k$. The mark $\theta^n_k$ is independent of $\mathcal Q^n_k$. Hence the conditional probability that the $k$-th arrival is routed to server $i$ is $p_{\mathcal R^n_i(t^n(k)-)}$, which makes $A^n_i-C^n_i$ a martingale.
--
--   **Formalization Note.** The event is restricted to $\{k\le A^n_0(t)\}$, where the $k$-th arrival has occurred by time $t$ and $t^n(k)\in(0,t]$; otherwise `arrivalEpoch` would be `sInf ∅ = 0`. The model equations hold almost surely, so the claim is stated modulo null sets. The epoch is `arrivalEpoch (S.A0 n ω) k` and the left limit is `Function.leftLim`. The indices $j\le k-1$ are written `j + 1 < k`, since `S.θ n (j + 1)` is the $(j+1)$-st mark.
-- source:
--   Atar–Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load-Balancing Model, arXiv:2409.15121v1, §4.1, p. 12, proof of Lemma 4.3 (history up to t^n(k)- recovered from the tuple; theta_k independent of it)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

/-- **The history before the `k`-th arrival does not involve `θ_k`** (Atar–Ichiba,
arXiv:2409.15121v1, §4.1, p. 12, proof of Lemma 4.3): for `k ≥ 1`, times `s, t`, `B ∈ Fⁿ_s` and a
rank `r`, the event `B ∩ {Aⁿ₀(s) < k ≤ Aⁿ₀(t)} ∩ {ℛⁿᵢ(tⁿ(k)−) = r}` coincides, up to a null set,
with an event of `σ{ℐⁿ, Eⁿ, 𝒵ⁿ, Aⁿ₀, θ_j : j ≤ k − 1}`. -/
theorem lemma_4_3_history_before_kth_arrival {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) {k : ℕ} (hk : 1 ≤ k) (s t : ℝ≥0)
    {B : Set Ω} (hB : MeasurableSet[historySigma S n s] B) (r : Fin N) :
    ∃ B' : Set Ω, MeasurableSet[
        MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
        MeasurableSpace.comap (S.A0 n) inferInstance ⊔
        (⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance)] B' ∧
      {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧
        rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = r}
        =ᵐ[S.P] B' := by sorry

end RankBasedSDI.LoadBalancing
