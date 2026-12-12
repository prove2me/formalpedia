-- Prove2me | Theorems.hex_a7.hex_82.Thm_Airr_9CNBJ8_RateInheritanceDavies_odd_parity_spectator_eigenvalues
-- name    : Airr_9CNBJ8.RateInheritanceDavies.odd_parity_spectator_eigenvalues
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:32:38.754465+00:00
-- url     : https://prove2.me/theorems/a782f1db-4946-5c30-a0a7-f39744fff06a
-- title:
--   Odd parity spectator eigenvalues: Theorem 39 (Exact Odd-Parity Anticommuting Spectator Mode Spectrum):
-- statement:
--   Theorem 39 (Exact Odd-Parity Anticommuting Spectator Mode Spectrum):
--       For an odd-parity Bogoliubov operator, each spectator mode `r` acts on diagonal `{|0⟩⟨0|, |1⟩⟨1|}`
--       coefficients `(a, b)` via `M_r(a, b) = (-γ₋(a + b), -γ₊(a + b))`: the parity vector `(1, -1)`
--       (representing `1 - 2 n_r`) is an exact zero eigenmode, and `(γ₋, γ₊)` (representing
--       `f_r (1 - n_r) + (1 - f_r) n_r`) has exact eigenvalue `-(γ₊ + γ₋)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9CNBJ8.RateInheritanceDavies.odd_parity_spectator_eigenvalues` from `lean/RateInheritanceDavies.lean` (`ARR-2025-1D8QJ84MY09CNBJ8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons", AIRR.SCIENCE record ARR-2025-1D8QJ84MY09CNBJ8, https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/ — lean/RateInheritanceDavies.lean#L1580-L1593

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem Airr_9CNBJ8.RateInheritanceDavies.odd_parity_spectator_eigenvalues (gp gm : RatQ) :
    let act : RatQ → RatQ → RatQ × RatQ := fun a b => (-(gm * (a + b)), -(gp * (a + b)))
    act 1 (-1) = (0, 0) ∧
    act gm gp = (-(gp + gm) * gm, -(gp + gm) * gp) := by sorry
