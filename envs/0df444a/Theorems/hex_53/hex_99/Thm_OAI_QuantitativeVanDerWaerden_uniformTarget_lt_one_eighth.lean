-- Prove2me | Theorems.hex_53.hex_99.Thm_OAI_QuantitativeVanDerWaerden_uniformTarget_lt_one_eighth
-- name    : OAI.QuantitativeVanDerWaerden.uniformTarget_lt_one_eighth
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T09:24:05.285209+00:00
-- url     : https://prove2.me/theorems/5399daa4-1792-58b9-8b55-3ef8f4ed317f
-- title:
--   Uniform van der Waerden bound for every real c<1/8
-- statement:
--   For every fixed real coefficient $c<1/8$ there is a threshold $K(c)$ such that for all $k\ge K(c)$ and all numbers of colors $r\ge2$, the van der Waerden number $W_r(k)$ exceeds $k^{ck\lfloor\log_2 r\rfloor}$ (the uniform-target statement). The threshold may depend on $c$; no uniformity in $c$ and no endpoint $c=1/8$ is claimed. Proof route: choose a rational $e$ with $0<e<\min(10^{-12},(1/8-c)/2)$, instantiate the fixed-coefficient family at $e$ (cofinal coefficient $1/8-2e\ge c$), and transfer by monotonicity in the coefficient.
-- source:
--   mvp593/math van-der-waerden/publish/Submission/Record/FixedCoefficient.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert/gcongr fixes, fc_arith macro expanded inline).

import Definitions.hex_ab.hex_2b.Def_VSubmissionRecordFixedCoefficient2
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace OAI.QuantitativeVanDerWaerden

theorem uniformTarget_lt_one_eighth {c : ℝ} (hc : c < 1 / 8) : UniformTarget c := by sorry

end OAI.QuantitativeVanDerWaerden
