-- Prove2me | Theorems.hex_c6.hex_f6.Thm_MlDsaParams_modulus_facts
-- name    : MlDsaParams.modulus_facts
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:37:37.470491+00:00
-- url     : https://prove2.me/theorems/c6f6b139-c024-578f-8d1c-906455156e12
-- title:
--   ML-DSA modulus is prime and zeta has order 512
-- statement:
--   **The modulus is prime and $\zeta$ has order 512.** For each of the three ML-DSA parameter sets, $q=8380417$ is prime, $\zeta=1753$ satisfies $\zeta^{256}=-1$ in $\mathbb Z/q$, and $\zeta$ has multiplicative order exactly $512$. FIPS 204 Table 1 and Section 2.5 call $\zeta$ a 512th root of unity. The statement also shows it is primitive. Limits: arithmetic about the parameters only; it says nothing about the NTT algorithms or about the security of ML-DSA.
-- source:
--   NIST FIPS 204 Section 4 Table 1 and Section 2.5 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf)

import Mathlib
import Definitions.hex_84.hex_d9.Def_MlDsaParams

namespace MlDsaParams

/-- FIPS 204 Table 1: for each of the three parameter sets the modulus `q` is prime and `zeta` is
a root of unity of order exactly 512 in `ZMod q` (`zeta ^ 256 = -1`). -/
theorem modulus_facts :
    ∀ P ∈ [mlDsa44, mlDsa65, mlDsa87],
      Nat.Prime P.q ∧ ((P.zeta : ZMod P.q) ^ 256 = -1) ∧ orderOf (P.zeta : ZMod P.q) = 512 := by sorry

end MlDsaParams
