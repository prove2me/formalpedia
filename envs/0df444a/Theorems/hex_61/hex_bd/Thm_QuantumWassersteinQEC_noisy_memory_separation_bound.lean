-- Prove2me | Theorems.hex_61.hex_bd.Thm_QuantumWassersteinQEC_noisy_memory_separation_bound
-- name    : QuantumWassersteinQEC.noisy_memory_separation_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:46:20.698963+00:00
-- url     : https://prove2.me/theorems/61bd5a58-4d0f-5676-8abc-d40d4342ce99
-- title:
--   Noisy memory separation bound: Exact integer-scaled arithmetic for the Noisy-Memory Separation Corollary:
-- statement:
--   Exact integer-scaled arithmetic for the Noisy-Memory Separation Corollary:
--       if `W₁(ρ, σ) ≥ δ` and `W₁(N(ρ), ρ) ≤ E`, `W₁(N(σ), σ) ≤ E`,
--       then by triangle inequality `W₁(N(ρ), N(σ)) ≥ δ - 2E`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.noisy_memory_separation_bound` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L195-L202

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.noisy_memory_separation_bound (delta w_out d_rho d_sig E : Int)
    (h_tri : delta ≤ d_rho + w_out + d_sig)
    (h_r : d_rho ≤ E) (h_s : d_sig ≤ E) :
    delta - 2 * E ≤ w_out := by sorry
