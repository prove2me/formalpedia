-- Prove2me | Theorems.hex_92.hex_cf.Thm_Eden_radiusSq_frequencyEvolution
-- name    : Eden.radiusSq_frequencyEvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:54:44.821198+00:00
-- url     : https://prove2.me/theorems/92cffbfc-75fb-468f-bc01-7753d868732c
-- title:
--   Eden: radius Sq frequency Evolution
-- statement:
--   Both squared-radius trajectories are identical throughout the frequency family.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyEvolution.lean#L67-L72
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyEvolution.lean#L67-L72

import Definitions.hex_b3.hex_52.Def_Eden_Evolution
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_ff.hex_cf.Def_Eden_FrequencyEvolution
set_option autoImplicit true
noncomputable section
open Eden

theorem Eden.radiusSq_frequencyEvolution (c ν : ℝ) {t : ℝ} (ht : 0 ≤ t) (p : PhaseSpace) :
    radiusSq₁ (frequencyEvolution c ν t p) = squaredRadiusEvolution t (radiusSq₁ p) ∧
    radiusSq₂ (frequencyEvolution c ν t p) = squaredRadiusEvolution t (radiusSq₂ p) := by sorry
