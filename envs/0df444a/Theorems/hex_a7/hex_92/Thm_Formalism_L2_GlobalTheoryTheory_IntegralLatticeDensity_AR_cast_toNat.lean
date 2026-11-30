-- Prove2me | Theorems.hex_a7.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_cast_toNat
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.cast_toNat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:30.092023+00:00
-- url     : https://prove2.me/theorems/a79231aa-33e5-5b34-85a2-97efbff6d181
-- title:
--   AR: cast to Nat
-- statement:
--   The AR construction uses the cast to Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L125-L126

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.cast_toNat (n : ℤ) (h : 0 ≤ n) : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by sorry
