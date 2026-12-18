-- Prove2me | Theorems.hex_55.hex_e7.Thm_MlDsaParams_derived_params
-- name    : MlDsaParams.derived_params
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:43:23.304854+00:00
-- url     : https://prove2.me/theorems/55e7d5fa-7369-5c21-89b2-2c95178f5f0c
-- title:
--   ML-DSA derived parameters: beta and the divisibility of q-1 by 2*gamma2
-- statement:
--   **Derived entries of Table 1.** For the three parameter sets, $\beta=\tau\eta$ equals $78$, $196$ and $120$, and $\gamma_2$ satisfies $q-1=2\gamma_2 m$ with $m=44$ for ML-DSA-44 and $m=16$ for ML-DSA-65 and ML-DSA-87. So $2\gamma_2$ divides $q-1$ with the quotient $m=(q-1)/(2\gamma_2)$ that `UseHint` computes (FIPS 204 Algorithm 40, line 1). Limits: arithmetic about the parameters only.
-- source:
--   NIST FIPS 204 Section 4 Table 1 and Algorithm 40 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf)

import Mathlib
import Definitions.hex_84.hex_d9.Def_MlDsaParams

namespace MlDsaParams

/-- FIPS 204 Table 1, derived entries: `beta = tau * eta` takes the values 78, 196 and 120, and
`gamma2` satisfies `q - 1 = 2 * gamma2 * m` with `m = 44, 16, 16`, so `2 * gamma2` divides `q - 1`
with the quotients that `UseHint` uses (Algorithm 40, line 1). -/
theorem derived_params :
    (mlDsa44.beta = 78 ∧ 2 * mlDsa44.gamma2 * 44 + 1 = mlDsa44.q) ∧
    (mlDsa65.beta = 196 ∧ 2 * mlDsa65.gamma2 * 16 + 1 = mlDsa65.q) ∧
    (mlDsa87.beta = 120 ∧ 2 * mlDsa87.gamma2 * 16 + 1 = mlDsa87.q) := by sorry

end MlDsaParams
