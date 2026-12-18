-- Prove2me | Theorems.hex_c5.hex_55.Thm_MlDsaRound_highBits_stable
-- name    : MlDsaRound.highBits_stable
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:11:02.986117+00:00
-- url     : https://prove2.me/theorems/c555fddd-4bbe-556a-a074-f8cfb55c3ffc
-- title:
--   HighBits is unchanged by a perturbation below gamma2 minus beta
-- statement:
--   **High bits are stable under small perturbations.** Let $q=2\gamma_2m+1$ with $\gamma_2,m>0$, let $\beta\in\mathbb N$, and let $s,r$ be integers with $|s|\le\beta$ and $|\mathrm{LowBits}(r)|<\gamma_2-\beta$. Then $\mathrm{HighBits}(r+s)=\mathrm{HighBits}(r)$. In ML-DSA signing (Algorithm 7, lines 21 to 23) the check $\|\mathbf r_0\|_\infty<\gamma_2-\beta$ together with $\|c\mathbf s_2\|_\infty\le\beta$ is what lets the verifier recover the signer's commitment $\mathbf w_1$ from $\mathbf w-c\mathbf s_2$. Limits: one coefficient; the bound on $\|c\mathbf s_2\|_\infty$ is not part of this statement. The hypothesis $|\mathrm{LowBits}(r)|<\gamma_2-\beta$ is needed: without it the conclusion fails for some $r$.
-- source:
--   NIST FIPS 204 Section 7.4 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf), Algorithms 36 to 38 and Algorithm 7 lines 21 to 23

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound

namespace MlDsaRound

/-- Stability of the high bits (the property used by FIPS 204 Algorithm 7, lines 21 to 23, and
discussed in Section 2.4 of the CRYSTALS-Dilithium specification cited by Section 7.4): if
`q = 2 * gamma2 * m + 1`, `|s| ≤ beta` and `|LowBits r| < gamma2 - beta`, then adding `s` to `r`
does not change the high bits. -/
theorem highBits_stable (q gamma2 m beta : ℕ) (hg : 0 < gamma2) (hm : 0 < m)
    (hq : q = 2 * gamma2 * m + 1) (s r : ℤ) (hs : |s| ≤ (beta : ℤ))
    (hlow : |lowBits q gamma2 r| < (gamma2 : ℤ) - beta) :
    highBits q gamma2 (r + s) = highBits q gamma2 r := by sorry

end MlDsaRound
