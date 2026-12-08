-- Prove2me | Theorems.hex_7e.hex_e9.Thm_BNSNoisyChannel_teleport_capacity
-- name    : BNSNoisyChannel.teleport_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:41.903738+00:00
-- url     : https://prove2.me/theorems/7ee9a6c9-2de2-5a93-af4a-76291051321f
-- title:
--   Eq. (11.34) — $0=C(\mathcal N)<C(\{\mathcal N_m\})=1$ for the teleportation Pauli channel
-- statement:
--   On the qubit $\mathbb C^2$ let $\mathcal N_m(X)=\sigma_mX\sigma_m/4$ ($\sigma_0=I,\sigma_1=\sigma_x,\sigma_2=\sigma_y,\sigma_3=\sigma_z$) and $\mathcal N=\sum_m\mathcal N_m$. Then $\mathcal N(X)=\operatorname{tr}(X)\,I/2$ (11.5)–(11.6), $\mathcal N(X)=\operatorname{tr}_E\big(U(X\otimes I/4)U^\dagger\big)$ for $U$ of (11.3) (11.4), every $\mathcal N_m$ is a quantum operation and $\mathcal N$ is trace-preserving. For every source space $\mathbb C^s$ with $\dim\mathbb C^s\ge2$: the general-encoding bound has $C_n(\mathcal N)=0$ for every $n$ and $C(\mathcal N)=0$ (11.7); the observed bound has $C_n(\{\mathcal N_m\})=n$ for every $n$ and $C(\{\mathcal N_m\})=1$; hence $0=C(\mathcal N)<C(\{\mathcal N_m\})=1$.
--
--   Differences from the source:
--   - generalization: the qubit source of the teleportation example (H_s = H_c = C^2) → every source space C^s with dim >= 2; reason: the computation only needs a 2^n-dimensional subspace of H_s^{tensor n} for the encoding; s = Fin 2 is the paper's case (with dim H_s = 1 the observed bound would be 0)
--   - generalization: 0 = C(N) < C({N_m}) = 1 → additionally C_n(N) = 0 and C_n({N_m}) = n for every n, and both limits exist; reason: the paper's values (11.7), (11.12) are obtained from these exact values of C_n
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - generalization: (11.6) N(rho) = I/2 for density operators rho → N(X) = tr(X) I/2 for every operator X; reason: the linear extension of (11.5); on a density operator tr(rho) = 1 gives (11.6)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eq. (11.34): 0 = C(N) < C({N_m}) = 1 for the teleportation channel (Sec. XI), p. 23

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity
import Definitions.hex_08.hex_9c.Def_BNSNoisyChannel_Examples

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. XI, Eqs. (11.3)–(11.12) and (11.34), pp. 20–23: on the qubit `ℂ²` with
`N_m(X) = σ_m X σ_m / 4` (`σ₀ = I`, `σ₁ = σ_x`, `σ₂ = σ_y`, `σ₃ = σ_z`) and `N = Σ_m N_m`:
`N(X) = tr(X) I/2` (11.5)–(11.6), `N(X) = tr_E(U (X ⊗ I/4) U†)` for `U` of (11.3) (11.4), every `N_m`
is a quantum operation and `N` is trace-preserving; and for every source space `ℂ^s` with
`dim ≥ 2`, the general-encoding bound has `C_n(N) = 0` for all `n` and `C(N) = 0` (11.7), the
observed bound has `C_n({N_m}) = n` for all `n` and `C({N_m}) = 1`, so `0 = C(N) < C({N_m}) = 1`. -/
theorem teleport_capacity :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∑ m, teleOutcome m) X = (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, teleDilation X = (∑ m, teleOutcome m) X) ∧
    (∀ m, IsQuantumOperation (teleOutcome m)) ∧ IsChannel (∑ m, teleOutcome m) ∧
    ∀ {s : Type} [Fintype s] [DecidableEq s], 2 ≤ Fintype.card s →
      (∀ n : ℕ, capGeneralN s (∑ m, teleOutcome m) n = 0) ∧
      Tendsto (fun n : ℕ => capGeneralN s (∑ m, teleOutcome m) n / n) atTop
        (𝓝 (capGeneral s (∑ m, teleOutcome m))) ∧
      capGeneral s (∑ m, teleOutcome m) = 0 ∧
      (∀ n : ℕ, obsCapN s teleOutcome n = n) ∧
      Tendsto (fun n : ℕ => obsCapN s teleOutcome n / n) atTop (𝓝 (obsCap s teleOutcome)) ∧
      obsCap s teleOutcome = 1 ∧
      capGeneral s (∑ m, teleOutcome m) < obsCap s teleOutcome := by sorry

end BNSNoisyChannel
