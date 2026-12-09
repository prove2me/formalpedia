-- Prove2me | Theorems.hex_5d.hex_b9.Thm_DistanceLaplacianBrouwerCore_cert_midpoint_clique_violations
-- name    : DistanceLaplacianBrouwerCore.cert_midpoint_clique_violations
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:01:07.390742+00:00
-- url     : https://prove2.me/theorems/5db9ab30-1f7c-558b-87c8-113539959ca3
-- title:
--   Cert midpoint clique violations: Zero-axiom kernel certificate: concrete strict diagonal violations W(S) - W(T) - C(r+2, 3) > 0
-- statement:
--   Zero-axiom kernel certificate: concrete strict diagonal violations W(S) - W(T) - C(r+2, 3) > 0
--       for midpoint-clique path graphs G(D, a) at D = 20 (a = 10, h = 2), D = 40 (a = 37, h = 3),
--       and D = 100 (a = 157, h = 6).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianBrouwerCore.cert_midpoint_clique_violations` from `src/lean/DistanceLaplacianBrouwerCore.lean` (`ARR-2026-5VQH8XHREM9JRBJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture", AIRR.SCIENCE record ARR-2026-5VQH8XHREM9JRBJD, https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/ (DOI: 10.5281/zenodo.24731163) â€” src/lean/DistanceLaplacianBrouwerCore.lean#L463-L475

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem DistanceLaplacianBrouwerCore.cert_midpoint_clique_violations :
    let diagGap (M h a : Nat) : Bool :=
      let p := M - h
      let lhs := 6 * ((2 * h - 1) * p * p - p)
      let rhs := 2 * h * (2 * h + 1) * (2 * h + 2) + 3 * a * (a - 1) + 6 * a * (h * h + 3 * h + 1)
      lhs > rhs
    diagGap 10 2 10 = true ∧
    diagGap 20 3 37 = true ∧
    diagGap 50 6 157 = true := by sorry
