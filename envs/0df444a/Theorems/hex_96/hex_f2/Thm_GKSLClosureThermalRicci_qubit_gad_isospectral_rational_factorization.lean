-- Prove2me | Theorems.hex_96.hex_f2.Thm_GKSLClosureThermalRicci_qubit_gad_isospectral_rational_factorization
-- name    : GKSLClosureThermalRicci.qubit_gad_isospectral_rational_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:00:09.600928+00:00
-- url     : https://prove2.me/theorems/96f247ae-a991-5229-b7ce-45ec88af02ce
-- title:
--   Qubit gad isospectral rational factorization: Theorem 6 (Exact Rational Factorization at the Isospectral Crossing `g = 1/4`, Theorem 4.1):
-- statement:
--   Theorem 6 (Exact Rational Factorization at the Isospectral Crossing `g = 1/4`, Theorem 4.1):
--       At `g = 1/4` (`s = p + q`), `Tr M_GAD = 2 + pq/s^2` and `det M_GAD = (3/2)*(1/2 + pq/s^2)`,
--       so the characteristic polynomial splits completely over `Q` for ALL `p in [0, 1]`, yielding
--       exact rational curvature `kappa_BE^cb(p, 1/4, omega) = 1/2 + p*(1 - p)` (and upper root `3/2`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.qubit_gad_isospectral_rational_factorization` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L119-L127

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.qubit_gad_isospectral_rational_factorization (p q kn kd : Int) :
    let s := p + q
    4 * s * s * kn * kn - 4 * (2 * s * s + p * q) * kn * kd + 3 * (s * s + 2 * p * q) * kd * kd
    = (2 * kn - 3 * kd) * (2 * s * s * kn - (s * s + 2 * p * q) * kd) := by sorry
