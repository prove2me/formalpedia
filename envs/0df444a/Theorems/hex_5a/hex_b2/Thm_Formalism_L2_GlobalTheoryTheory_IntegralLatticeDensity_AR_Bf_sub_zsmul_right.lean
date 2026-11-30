-- Prove2me | Theorems.hex_5a.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_Bf_sub_zsmul_right
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.Bf_sub_zsmul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:26.289129+00:00
-- url     : https://prove2.me/theorems/5ab210f7-7921-5720-a012-d14ec8be8b6c
-- title:
--   AR: Bf sub zsmul right
-- statement:
--   The AR construction uses the Bf sub zsmul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L108-L111

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_df.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterionSecond
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR
open Formalism.MainNotions.TaylorLogMetric

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.Bf_sub_zsmul_right (w₁ u w : ℂ) (q : ℤ) : Bf w₁ (u - q • w) = Bf w₁ u - q * Bf w₁ w := by sorry
