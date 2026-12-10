-- Prove2me | Theorems.hex_ba.hex_e3.Thm_BlumeMayle2026_example_51_40
-- name    : BlumeMayle2026.example_51_40
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:38.970167+00:00
-- url     : https://prove2.me/theorems/bae35ca3-e3e1-5bf5-aa4a-66199e9b6fb7
-- title:
--   Example: $(51,91)$ with $h=40$ is a simultaneous totient and divisor-sum jump
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **A new jump instance.** A simultaneous jump is a pair $(n,h)$ with $\varphi(n+h)=\varphi(n)+h$ and $\sigma(n+h)=\sigma(n)+h$, where $\varphi$ is Euler's totient and $\sigma$ the sum-of-divisors function. The platform already records the instances $(65,77)$ with $h=12$ and $(7337,7657)$ with $h=320$.
--
--   This variation poses the smaller composite-to-composite instance $n=51$, $h=40$, landing at $91=7\cdot13$:
--
--   $$\varphi(91)=\varphi(51)+40,\qquad \sigma(91)=\sigma(51)+40.$$
--
--   Indeed $\varphi(51)=32$ and $\varphi(91)=72$, while $\sigma(51)=72$ and $\sigma(91)=112$; exhaustive search (December 2026) finds this to be the smallest composite pair $(n,n+h)$ with both endpoints composite and $n\ge 50$ beyond the recorded families. A disproof is a direct finite computation of $\varphi$ and $\sigma$ at $51$ and $91$.
--
--   **Formalization Note.** `Jump` is that of `Definitions.Def_BlumeMayle2026_Defs`, with `Nat.totient` and `ArithmeticFunction.sigma 1`.
--
--   **Why this is a variation.** Why this is a variation. The December 2026 wave proved two jump examples; this poses the next smallest composite-to-composite instance, continuing the same series at its first untried size.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   New instance in the BlumeMayle2026.example series (examples 65_12 and 7337_320 Proved, Dec 2026; Blume--Mayle 2026, arXiv:2612.11267), Definitions.Def_BlumeMayle2026_Defs. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

/-- Example: $(51, 91)$ with $h = 40$ is a simultaneous jump of the totient and
sum-of-divisors functions at the composite $51$, landing at the composite $91$. -/
theorem example_51_40 : Jump 51 40 := by sorry

end BlumeMayle2026
