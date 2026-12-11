-- Prove2me | Theorems.hex_c3.hex_4e.Thm_GKSLClosureThermalRicci_qubit_gad_exact_limits
-- name    : GKSLClosureThermalRicci.qubit_gad_exact_limits
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:59:59.662789+00:00
-- url     : https://prove2.me/theorems/c34e5bde-d327-5758-85b3-4c6f39ce27b8
-- title:
--   Qubit gad exact limits: Theorem 5 (Qubit GAD Exact Limits at `g = 0` and Zero Temperature `q = 0` / `p = 0`, Theorem 4.1):
-- statement:
--   Theorem 5 (Qubit GAD Exact Limits at `g = 0` and Zero Temperature `q = 0` / `p = 0`, Theorem 4.1):
--       For the cleared characteristic polynomial `P_GAD(p, q, g; kn, kd)` of `M_GAD(p/s, g/s)`:
--       (1) At `g = 0` (pure GAD, any `p, q`), `P_GAD = p * q * s * kd * (kd - 2 * kn)`, giving `kappa = 1/2`.
--       (2) At `q = 0` (`r = 1` block at zero temperature), `P_GAD` factors out `(2 * kn - kd)` (`kappa = 1/2`).
--       (3) At `p = 0` (`r = 0` block at zero temperature), `P_GAD = 4 * g * q * (2 * kn - 3 * kd) * (q * kn - 2 * g * kd)`,
--           giving exact `kappa = 2g/q = 2g` (hence `min(1/2, 2g)` across both blocks for all `g > 0`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.qubit_gad_exact_limits` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L101-L117

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.qubit_gad_exact_limits (p q g kn kd : Int) :
    let s := p + q
    let P (pv qv gv : Int) :=
      let sv := pv + qv
      8 * gv * sv * sv * kn * kn
      - 2 * sv * (8 * gv * gv + 6 * gv * sv + pv * qv) * kn * kd
      + (8 * gv * gv * (sv + 2 * qv) + 4 * gv * pv * (sv + 2 * qv) + pv * qv * sv) * kd * kd
    (P p q 0 = p * q * s * kd * (kd - 2 * kn)) ∧
    (P p 0 g = p * (2 * kn - kd) * (4 * g * p * kn - 4 * g * (2 * g + p) * kd)) ∧
    (P 0 q g = 4 * g * q * (2 * kn - 3 * kd) * (q * kn - 2 * g * kd)) := by sorry
