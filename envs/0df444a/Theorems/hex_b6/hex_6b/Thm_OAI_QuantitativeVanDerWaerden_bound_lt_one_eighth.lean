-- Prove2me | Theorems.hex_b6.hex_6b.Thm_OAI_QuantitativeVanDerWaerden_bound_lt_one_eighth
-- name    : OAI.QuantitativeVanDerWaerden.bound_lt_one_eighth
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T09:27:05.588533+00:00
-- url     : https://prove2.me/theorems/b66b3a52-136c-5310-b642-1bb0eaf3a654
-- title:
--   Rational van der Waerden Bound for every c<1/8
-- statement:
--   For every rational $c<1/8$, the leaderboard `Bound c` predicate holds: a threshold $K(c)$ such that $W_r(k) > k^{ck\lfloor\log_2 r\rfloor}$ for all $k\ge K(c)$, $r\ge2$ (statement form of the uniform real-coefficient theorem).
-- source:
--   mvp593/math van-der-waerden/publish/Submission/Record/FixedCoefficient.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert/gcongr fixes, fc_arith macro expanded inline).

import Definitions.hex_ab.hex_2b.Def_VSubmissionRecordFixedCoefficient2
import Theorems.hex_53.hex_99.Thm_OAI_QuantitativeVanDerWaerden_uniformTarget_lt_one_eighth
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace OAI.QuantitativeVanDerWaerden

theorem bound_lt_one_eighth {c : ℚ} (hc : c < 1 / 8) :
    BigOSpeedrun.VanDerWaerden.Bound c := by sorry

end OAI.QuantitativeVanDerWaerden
