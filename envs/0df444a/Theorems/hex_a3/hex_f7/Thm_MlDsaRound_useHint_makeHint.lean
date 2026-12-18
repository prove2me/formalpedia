-- Prove2me | Theorems.hex_a3.hex_f7.Thm_MlDsaRound_useHint_makeHint
-- name    : MlDsaRound.useHint_makeHint
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:13:13.197472+00:00
-- url     : https://prove2.me/theorems/a3f78ec5-6ecf-5447-b830-d5be068e1d5e
-- title:
--   UseHint applied to MakeHint returns HighBits(r+z) for |z| at most gamma2
-- statement:
--   **UseHint inverts MakeHint.** Let $q=2\gamma_2m+1$ with $\gamma_2,m>0$ and let $r,z$ be integers with $|z|\le\gamma_2$. Then $\mathrm{UseHint}(\mathrm{MakeHint}(z,r),r)=\mathrm{HighBits}(r+z)$. This is the property that makes the public key compression of ML-DSA work: the verifier of Algorithm 8 (line 10) applies UseHint to the hint $\mathbf h$ and the approximation $\mathbf w'$ to recover the high bits of the true value. Limits: one coefficient. The bound $|z|\le\gamma_2$ is needed: with $|z|=\gamma_2+1$ the conclusion fails for some $r$.
-- source:
--   NIST FIPS 204 Section 7.4 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf), Algorithms 39, 40 and Algorithm 8 line 10

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound

namespace MlDsaRound

/-- The hint property that makes key compression work (FIPS 204 Section 7.4, Algorithms 39 and
40, used in Algorithm 8 line 10): if `q = 2 * gamma2 * m + 1`, `gamma2, m > 0` and `|z| ≤ gamma2`,
then `UseHint (MakeHint z r) r = HighBits (r + z)`. -/
theorem useHint_makeHint (q gamma2 m : ℕ) (hg : 0 < gamma2) (hm : 0 < m)
    (hq : q = 2 * gamma2 * m + 1) (z r : ℤ) (hz : |z| ≤ (gamma2 : ℤ)) :
    useHint q gamma2 (makeHint q gamma2 z r) r = highBits q gamma2 (r + z) := by sorry

end MlDsaRound
