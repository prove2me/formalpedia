-- Prove2me | Theorems.hex_5a.hex_00.Thm_ElliottHalberstam_ehLevel_of_ehLevelTheta
-- name    : ElliottHalberstam.ehLevel_of_ehLevelTheta
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:51:59.821032+00:00
-- url     : https://prove2.me/theorems/5a0077af-096e-5439-bc16-8330ecf65adc
-- title:
--   From the ϑ form to the π form of EH, with a small loss in the level
-- statement:
--   Let $0 < \theta < \theta' \le 1$. If the level-$\theta'$ Elliott–Halberstam bound holds in the $\vartheta$ form, then the level-$\theta$ bound holds in the $\pi$ form: for every $A>0$,
--   $$\sum_{1\le q\le x^\theta}\max_{(a,q)=1}\Big|\pi(x;q,a) - \frac{\pi(x)}{\varphi(q)}\Big| \ll_A \frac{x}{(\log x)^A}\qquad (x > 2 \text{ an integer}).$$
--
--   _Role:_ one direction of the equivalence of the $\pi$ and $\vartheta$ forms.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L365-L403

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.ehLevel_of_ehLevelTheta {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevelTheta θ') : EHLevel θ := by sorry
