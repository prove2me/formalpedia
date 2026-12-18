-- Prove2me | Theorems.hex_d8.hex_d7.Thm_OracleDistill_lemma_3
-- name    : OracleDistill.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:08.568276+00:00
-- url     : https://prove2.me/theorems/d8d7d987-26b2-518a-910d-843fae5ad3f0
-- title:
--   Lemma 3 — hybrid argument: errors add over T replaced channels
-- statement:
--   (Hybrid argument; arXiv:2609.31596v1, Lemma 3, p. 30). Consider a process that prepares a state `ρ` and then applies channels `V₀, Λ₁, V₁, …, Λ_T, V_T` in sequence. If each `Λ_t` is replaced by a channel `Λ'_t` with `‖Λ_t − Λ'_t‖⋄ ≤ ϵ_t`, then the final state changes by at most `∑_{t=1}^T ϵ_t` in trace norm, and the outcome distribution of any measurement of the final state changes by at most `∑_{t=1}^T ϵ_t` in total variation distance. The channels act on one finite space `S`; `Λ`, `Λ'`, `ϵ` are indexed by `Fin T` (`t = 1, …, T` shifted to `0, …, T-1`); a measurement is a POVM `{M_y}` and the total variation distance is `(1/2) ∑_y |tr(M_y ρ_T) − tr(M_y ρ'_T)|`.
--
--   Differences from the source:
--   - encoding: a process through registers that may change between the channels; measurement outcome distribution; total variation distance → all channels act on one finite register S; the measurement is a POVM {M_y}; total variation = (1/2)∑_y |tr(M_y ρ_T) − tr(M_y ρ′_T)|; indices t = 1..T shifted to Fin T; reason: a process through several registers embeds into one register (their direct sum, each channel extended by the same map off its input), which changes no diamond distance and no output; the bound Σϵ_t is kept unhalved as printed
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 3, p. 30

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 3** (Hybrid argument; arXiv:2609.31596v1, Lemma 3, p. 30). Consider a process that
prepares a state `ρ` and then applies channels `V₀, Λ₁, V₁, …, Λ_T, V_T` in sequence. If each `Λ_t`
is replaced by a channel `Λ'_t` with `‖Λ_t − Λ'_t‖⋄ ≤ ϵ_t`, then the final state changes by at most
`∑_{t=1}^T ϵ_t` in trace norm, and the outcome distribution of any measurement of the final state
changes by at most `∑_{t=1}^T ϵ_t` in total variation distance.

The channels act on one finite space `S`; `Λ`, `Λ'`, `ϵ` are indexed by `Fin T` (`t = 1, …, T`
shifted to `0, …, T-1`); a measurement is a POVM `{M_y}` and the total variation distance is
`(1/2) ∑_y |tr(M_y ρ_T) − tr(M_y ρ'_T)|`. -/
theorem lemma_3 {S : Type} [Fintype S] [DecidableEq S] {T : ℕ} (V : Fin (T + 1) → Superop S S)
    (Λ Λ' : Fin T → Superop S S) (ϵ : Fin T → ℝ) (ρ : Matrix S S ℂ)
    (hV : ∀ t, IsChannel (V t)) (hΛ : ∀ t, IsChannel (Λ t)) (hΛ' : ∀ t, IsChannel (Λ' t))
    (hρ : IsDensity ρ) (hϵ : ∀ t, dnorm (Λ t - Λ' t) ≤ ϵ t) :
    traceNorm (chainChan V Λ ρ - chainChan V Λ' ρ) ≤ ∑ t, ϵ t ∧
      ∀ (Y : Type) [Fintype Y] (M : Y → Matrix S S ℂ), (∀ y, (M y).PosSemidef) → ∑ y, M y = 1 →
        (1 / 2) * ∑ y, |(M y * chainChan V Λ ρ).trace.re - (M y * chainChan V Λ' ρ).trace.re|
          ≤ ∑ t, ϵ t := by sorry

end OracleDistill
