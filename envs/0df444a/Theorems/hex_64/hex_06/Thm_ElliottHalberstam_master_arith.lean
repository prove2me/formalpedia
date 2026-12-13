-- Prove2me | Theorems.hex_64.hex_06.Thm_ElliottHalberstam_master_arith
-- name    : ElliottHalberstam.master_arith
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:52:55.788607+00:00
-- url     : https://prove2.me/theorems/64062310-62a6-5d1a-b658-0d547d5eab77
-- title:
--   The size of the explicit inequality after choosing the parameters
-- statement:
--   An inequality between non-negative reals: under the hypotheses listed in the Lean statement (bounds such as $S_\varphi \le 8L^2$, $\mathrm{small} \le Q_1^2 w$, $J_Q, J_N \le 3L$, $\psi_V \le 4bL$, $Q \le a$, $p \le Q_1 \le cp$, $U \le 2b$, $N \le x$, $r \le s_U$, $s_N \le s$), the right-hand side of the explicit Bombieri–Vinogradov inequality is at most
--   $$8c^2L^2p^2w + 384L^4ab + 384L^4a^2b + 1536L^4a^2b^2 + 5040L^6\frac xp + 12240L^6\frac xr + 7200L^6as + La^2 .$$
--   Here $L = \log x$, $a = x^\theta$, $b = x^\eta$, $p = (\log x)^B$, $r = \sqrt{x^\eta}$, $s = \sqrt x$ and $w$ is the Siegel–Walfisz bound.
--
--   _Role:_ the bookkeeping that turns the explicit inequality into the final $x/(\log x)^A$ bound.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/BombieriVinogradov.lean#L25-L92

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Definitions.hex_b5.hex_bc.Def_EH_SiegelWalfisz
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.master_arith {L a b p r s x w c Sφ small JQ JN lN lN1 ψV Q Q₁ U N sU sN : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hr : 0 < r) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (_ : 0 ≤ c)
    (_ : 0 ≤ Sφ) (hSφ : Sφ ≤ 8 * L ^ 2) (hsmall0 : 0 ≤ small)
    (hsmall : small ≤ Q₁ ^ 2 * w)
    (hJQ0 : 0 ≤ JQ) (hJQ : JQ ≤ 3 * L) (hJN0 : 0 ≤ JN) (hJN : JN ≤ 3 * L)
    (hlN0 : 0 ≤ lN) (hlN : lN ≤ L) (hlN10 : 0 ≤ lN1) (hlN1 : lN1 ≤ 5 * L)
    (hψ0 : 0 ≤ ψV) (hψ : ψV ≤ 4 * b * L)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ a) (hQ₁p : p ≤ Q₁) (hQ₁ : Q₁ ≤ c * p)
    (hU0 : 0 ≤ U) (hU : U ≤ 2 * b) (hN0 : 0 ≤ N) (hN : N ≤ x)
    (hsU : r ≤ sU) (hsN0 : 0 ≤ sN) (hsN : sN ≤ s) :
    Sφ * (small + JQ * (4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
        JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN))))) +
      Q ^ 2 * lN ≤
    8 * c ^ 2 * (L ^ 2 * p ^ 2 * w) + 384 * (L ^ 4 * (a * b)) + 384 * (L ^ 4 * (a ^ 2 * b)) +
      1536 * (L ^ 4 * (a ^ 2 * b ^ 2)) + 5040 * (L ^ 6 * (x / p)) + 12240 * (L ^ 6 * (x / r)) +
      7200 * (L ^ 6 * (a * s)) + L ^ 1 * a ^ 2 := by sorry
