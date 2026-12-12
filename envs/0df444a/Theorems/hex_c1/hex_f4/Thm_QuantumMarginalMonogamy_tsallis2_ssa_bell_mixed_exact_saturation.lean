-- Prove2me | Theorems.hex_c1.hex_f4.Thm_QuantumMarginalMonogamy_tsallis2_ssa_bell_mixed_exact_saturation
-- name    : QuantumMarginalMonogamy.tsallis2_ssa_bell_mixed_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:28.001631+00:00
-- url     : https://prove2.me/theorems/c1f49955-8bf8-5b18-b46b-ea226ea49b9d
-- title:
--   Tsallis2 ssa bell mixed exact saturation: Theorem 6.1(e): Exact saturation of both the upper bound I_3^(2) = 2*I_2(A:C) and the
-- statement:
--   Theorem 6.1(e): Exact saturation of both the upper bound I_3^(2) = 2*I_2(A:C) and the
--       SSA violation floor Delta_SSA = -(1/2)*I_3^(2) = -(r-1)*(dC-1)/(r*dC) < 0 on |Phi^+_r>_{AB} x I_C/d_C.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.tsallis2_ssa_bell_mixed_exact_saturation` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L668-L694

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.tsallis2_ssa_bell_mixed_exact_saturation
    (r dC : Int) (hr : 2 ≤ r) (hdC : 2 ≤ dC) :
    let s := r * dC
    let pA := dC
    let pB := dC
    let pC := r
    let pAB := r * dC
    let pAC := 1
    let pBC := 1
    let pABC := r
    let I_AC := s - pA - pC + pAC
    let I3 := s - pA - pB - pC + pAB + pAC + pBC - pABC
    let Delta_SSA := pB + pABC - pAB - pBC
    I_AC = (r - 1) * (dC - 1) ∧
    I3 = 2 * I_AC ∧
    Delta_SSA = -I_AC ∧
    2 * Delta_SSA = -I3 ∧
    Delta_SSA < 0 := by sorry
