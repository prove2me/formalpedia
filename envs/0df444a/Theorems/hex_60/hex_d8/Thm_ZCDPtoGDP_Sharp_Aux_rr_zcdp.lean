-- Prove2me | Theorems.hex_60.hex_d8.Thm_ZCDPtoGDP_Sharp_Aux_rr_zcdp
-- name    : ZCDPtoGDP.Sharp.Aux.rr_zcdp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:01.149132+00:00
-- url     : https://prove2.me/theorems/60d84851-7325-5f1b-80be-4eb8bf0be4f6
-- title:
--   Randomized response satisfies $t\tanh(t/2)$-zCDP
-- statement:
--   Let $\sigma(t)=(1+e^{-t})^{-1}$. For every real $t$ and every order $\eta>1$,
--   $$D_\eta(\mathrm{Bern}(\sigma(t))\,\|\,\mathrm{Bern}(\sigma(-t)))\le \eta\, t\tanh(t/2)\quad\text{and}\quad D_\eta(\mathrm{Bern}(\sigma(-t))\,\|\,\mathrm{Bern}(\sigma(t)))\le \eta\, t\tanh(t/2).$$
--
--   Since $\mathrm{RR}_t(1)=\mathrm{Bern}(\sigma(t))$ and $\mathrm{RR}_t(0)=\mathrm{Bern}(\sigma(-t))$, this is the statement that binary randomized response $\mathrm{RR}_t$ is $t\tanh(t/2)$-zCDP (the zCDP half of Proposition 5).
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, Proposition 5, p. 5 (zCDP part; derived in [Ste24, HM26])

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem rr_zcdp (t η : ℝ) (hη : 1 < η) :
    renyiDiv η (bern (Real.sigmoid t)) (bern (Real.sigmoid (-t))) ≤
      ((t * Real.tanh (t / 2) * η : ℝ) : EReal) ∧
    renyiDiv η (bern (Real.sigmoid (-t))) (bern (Real.sigmoid t)) ≤
      ((t * Real.tanh (t / 2) * η : ℝ) : EReal) := by sorry

end ZCDPtoGDP.Sharp.Aux
