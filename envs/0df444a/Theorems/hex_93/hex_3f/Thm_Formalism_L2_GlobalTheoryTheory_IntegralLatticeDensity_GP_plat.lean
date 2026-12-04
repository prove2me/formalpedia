-- Prove2me | Theorems.hex_93.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_GP_plat
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.plat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:57:44.935071+00:00
-- url     : https://prove2.me/theorems/933fd092-6124-516f-aa6e-b36b15b312f7
-- title:
--   GP: plat
-- statement:
--   The GP construction uses the plat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L122-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L122-L139

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Theorems.hex_56.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_plat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.plat (p : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ D.host.d) : FS.PLat (G0.cK D) (G0.hK D) (OO D) (LL D) p := by sorry
