-- Prove2me | Theorems.hex_d1.hex_e8.Thm_BNSNoisyChannel_continuity_lemma
-- name    : BNSNoisyChannel.continuity_lemma
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:06.720336+00:00
-- url     : https://prove2.me/theorems/d1e81a76-fb11-54c8-a40b-3dea9fa3d7f0
-- title:
--   Lemma (continuity lemma for entanglement fidelity), Eq. (6.14) — $|F_e(\rho+\Delta,\mathcal E)-F_e(\rho,\mathcal E)|\le2\operatorname{tr}|\Delta|+(\operatorname{tr}|\Delta|)^2$
-- statement:
--   Let $\mathcal E$ be a trace-preserving quantum operation on $\mathbb C^a$, $\rho$ a density operator and $\Delta$ a Hermitian operator with $\operatorname{tr}\Delta=0$ ($\rho+\Delta$ need not be positive). Then
--   $$|F_e(\rho+\Delta,\mathcal E)-F_e(\rho,\mathcal E)|\le2\operatorname{tr}|\Delta|+(\operatorname{tr}|\Delta|)^2,$$
--   with $F_e$ the operator-sum expression (6.2) and $|\Delta|=\sqrt{\Delta^\dagger\Delta}$.
--
--   Differences from the source:
--   - reading: F_e(rho + Delta, E) with rho + Delta possibly not positive → the operator-sum expression (6.2), sum_i |tr(A_i X)|^2 / tr E(X), at X = rho + Delta; reason: the paper's proof applies (6.2) to rho + Delta (p. 8); (6.1) needs a purification, which a non-positive operator lacks
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Lemma (continuity lemma for entanglement fidelity), p. 8

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VI, Lemma (continuity lemma for entanglement fidelity), Eq. (6.14), p. 8: for a
trace-preserving quantum operation `E`, a density operator `ρ` and a Hermitian `Δ` with
`tr Δ = 0` (`ρ + Δ` need not be positive; `F_e` is the operator-sum expression (6.2)),
`|F_e(ρ + Δ, E) − F_e(ρ, E)| ≤ 2 tr|Δ| + (tr|Δ|)²`. -/
theorem continuity_lemma {a : Type} [Fintype a] [DecidableEq a] (E : Op a a) (hE : IsChannel E)
    (ρ Δ : Matrix a a ℂ) (hρ : IsDensity ρ) (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0) :
    |entFidelity (ρ + Δ) E - entFidelity ρ E| ≤ 2 * traceAbs Δ + traceAbs Δ ^ 2 := by sorry

end BNSNoisyChannel
