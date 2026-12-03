-- Prove2me | Theorems.hex_ce.hex_46.Thm_LeanNeuroTests_Neurons_reset_can_increase_distance
-- name    : LeanNeuroTests.Neurons.reset_can_increase_distance
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:14.872517+00:00
-- url     : https://prove2.me/theorems/ce465202-82c9-5315-868c-3563d29ca67c
-- title:
--   Threshold and reset can amplify a voltage perturbation
-- statement:
--   Take the exact rational discrete leaky integrate-and-fire update with decay $1/2$, threshold $3/4$, and reset $0$. With common drive $1$, compare initial voltages $v=49/100$ and $w=51/100$. If $F$ is the post-threshold-update map, show
--
--   $$|F(v)-F(w)|>|v-w|.$$
--
--   This concrete counterexample prevents treating the passive decay bound as a global nonexpansiveness condition for the spiking update.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuroTests/Neurons.lean#L52-L54

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

namespace LeanNeuroTests.Neurons
open LeanNeuro.Neurons

theorem reset_can_increase_distance :
    |LIF.step exampleLIF (49 / 100) 1 - LIF.step exampleLIF (51 / 100) 1| >
      |(49 / 100 : ℚ) - 51 / 100| := by sorry
end LeanNeuroTests.Neurons
