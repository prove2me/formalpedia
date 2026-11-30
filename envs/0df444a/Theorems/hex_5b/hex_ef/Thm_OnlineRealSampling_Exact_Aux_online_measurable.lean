-- Prove2me | Theorems.hex_5b.hex_ef.Thm_OnlineRealSampling_Exact_Aux_online_measurable
-- name    : OnlineRealSampling.Exact.Aux.online_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:55.341153+00:00
-- url     : https://prove2.me/theorems/5bef0781-f504-5c68-a6f7-c488de07f500
-- title:
--   Joint measurability of the online run
-- statement:
--   Let $\mathrm{env}$ be an admissible environment: it maps the external seed $\xi$ and the public history to a valid CDF oracle, measurably in $\xi$. For every $n$, the outcome of the first $n$ iterations of Algorithm 2 is a measurable function of the pair $(\xi,\omega)$ of seed and fair bits, in the following form: for every family $\Psi(\xi,o)$ indexed by the possible outcomes $o$ and measurable in $\xi$ for each $o$, the map
--
--   $$(\xi,\omega)\mapsto \Psi\big(\xi,\ \mathrm{onlineRun}_n(\xi,\omega)\big)$$
--
--   is measurable. This makes all expectations over the joint law $\mu\otimes\text{(fair bits)}$ in Theorem 1.2 amenable to Fubini–Tonelli.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 3 (online sampler model), Theorem 1.2

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Joint measurability of the online run in the external seed and the fair bits. -/
theorem online_measurable (w : ℕ) (ε : ℝ) {Ξ : Type} [MeasurableSpace Ξ]
    (env : Ξ → List ℕ → CDFOracle) (henv : AdmissibleEnv env) (n : ℕ) {β : Type}
    [MeasurableSpace β] (Ψ : Ξ → Option OnlineState → β) (hΨ : ∀ o, Measurable (fun ξ => Ψ ξ o)) :
    Measurable (fun p : Ξ × (ℕ → Bool) =>
      Ψ p.1 (onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n)) := by sorry
end OnlineRealSampling.Exact.Aux
