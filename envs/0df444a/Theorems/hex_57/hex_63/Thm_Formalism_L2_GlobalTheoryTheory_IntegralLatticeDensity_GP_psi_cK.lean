-- Prove2me | Theorems.hex_57.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_GP_psi_cK
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.psi_cK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:57:42.118173+00:00
-- url     : https://prove2.me/theorems/57639e76-76eb-5b36-b0d5-286cbe056a2b
-- title:
--   GP: psi c K
-- statement:
--   The GP construction uses the psi c K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L20-L21

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.psi_cK (t : D.host.K) : AR.psi D (G0.cK D t) = starRingEnd ℂ (AR.psi D t) := by sorry
