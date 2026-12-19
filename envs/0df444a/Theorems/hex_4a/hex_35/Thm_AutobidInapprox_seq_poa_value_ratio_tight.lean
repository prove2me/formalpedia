-- Prove2me | Theorems.hex_4a.hex_35.Thm_AutobidInapprox_seq_poa_value_ratio_tight
-- name    : AutobidInapprox.seq_poa_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:26:02.97094+00:00
-- url     : https://prove2.me/theorems/4a35f2be-0c83-5eeb-b8b2-0e2bc644a614
-- title:
--   Sequences: $\rho\,\mathrm{OPT}\le(2\rho-1)\overline{\mathrm{Wel}}_T+(\rho-1)|N|\beta$ is tight
-- statement:
--   This result shows that the value-ratio price-of-anarchy bound for second-price sequences,
--
--   $$
--   \rho\,\mathrm{OPT}\le(2\rho-1)\,\overline{\mathrm{Wel}}_T+(\rho-1)\,|N|\,\beta,
--   $$
--
--   is tight. Here $\overline{\mathrm{Wel}}_T$ is the time-averaged welfare of a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1).
--
--   **Claim.** Let $M$ be a cap, $\rho\in[1,M]$, and $T\ge1$ a horizon. There is a valid instance without reserve prices, with two autobidders and two items, whose values on each item are within a factor $\rho$ ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$). It has a second-price sequence of length $T$ satisfying the exact ($\beta=0$) time-average RoS constraints with
--
--   $$
--   \overline{\mathrm{Wel}}_T=1,\qquad\mathrm{OPT}=2-\tfrac1\rho,
--   $$
--
--   so the bound holds with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The value-ratio price-of-anarchy bound for second-price sequences is tight** (Definition 4.1,
p. 18, and Proposition 2.6, p. 9, of arXiv:2602.09110v1). For every cap `M`, every `ρ ∈ [1, M]` and
every horizon `T ≥ 1` there is a valid no-reserve instance with two autobidders and two items whose
values on each item are within a factor `ρ`, and a second-price sequence of length `T` satisfying the
exact (`β = 0`) time-average RoS constraints, with average welfare `1` and optimal welfare
`2 - 1/ρ`. Hence `ρ · OPT ≤ (2ρ - 1) · SeqWel + (ρ - 1) |N| β` holds with equality at `β = 0`. -/
theorem seq_poa_value_ratio_tight (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ I.seqWelfare T x = 1 ∧
      I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * I.optAllocWelfare =
        (2 * ρ - 1) * I.seqWelfare T x + (ρ - 1) * (Fintype.card (Fin 2) : ℝ) * 0 := by
  sorry

end AutobidInapprox
