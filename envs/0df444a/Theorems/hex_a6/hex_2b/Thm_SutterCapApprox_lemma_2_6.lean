-- Prove2me | Theorems.hex_a6.hex_2b.Thm_SutterCapApprox_lemma_2_6
-- name    : SutterCapApprox.lemma_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:48.717411+00:00
-- url     : https://prove2.me/theorems/a62bf2c6-f20f-5384-a89d-591c68356395
-- title:
--   Lemma 2.6: strong duality between (5) and (6)
-- statement:
--   Under Assumption 2.4 ($\gamma>0$), for density matrices $\rho_1,\dots,\rho_N$ on $\mathbb C^M$, $s\ge0$ and $S\ge0$ with $\{p\in\Delta_N:\langle p,s\rangle=S\}\neq\emptyset$: the optimal value of (5), $\max\{H(\sigma)-\sum_ip_iH(\rho_i):\sigma=\sum_ip_i\rho_i,\langle p,s\rangle=S,p\in\Delta_N,\sigma\in D(H)\}$, equals the optimal value $\inf_{\lambda\in H^M}G(\lambda)+F(\lambda)$ of (6).
--
--   Differences from the source:
--   - encoding: optimal values of (5) (max) and (6) (min) → EReal supremum and EReal infimum over Hermitian λ; reason: both are finite under the hypotheses
--   - encoding: G (and G_ν) as maxima over {p ∈ Δ_N : ⟨p, s⟩ = S} → hypothesis that this set is nonempty; reason: only excludes budgets for which the printed objects are undefined (maximum over an empty set)
--   - encoding: F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ (7) → its closed form log tr 2^{−λ} (9); reason: the equality is derived on p. 4 from Lemma 2.1
--   - encoding: the alphabet {1, …, N} and dim H = M → hypotheses 1 ≤ N, 1 ≤ M; reason: the paper's alphabet and Hilbert space are nonempty (density operators exist only for M ≥ 1)
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 2.6, p. 5

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 2.6, arXiv:1407.8202v1, p. 5. Strong duality holds between (5) and (6): the optimal
value of (5) equals `inf_{λ ∈ H^M} G(λ) + F(λ)` (under the standing Assumption 2.4). -/
theorem lemma_2_6 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ i, SuperaddPerm.IsDensity (ρ i))
    (hγ : 0 < gammaMin ρ)
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : 0 ≤ S) (hfeas : (feasEq s S).Nonempty) :
    prog5 ρ s S = ⨅ (lam : Matrix (Fin M) (Fin M) ℂ) (_ : lam.IsHermitian),
      ((Fdual lam + Gdual ρ s S lam : ℝ) : EReal) := by sorry

end SutterCapApprox
