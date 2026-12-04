-- Prove2me | Theorems.hex_50.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_card_eq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.G0.card_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:11.491358+00:00
-- url     : https://prove2.me/theorems/50784c93-9f23-50b6-93a8-dad5f452df7a
-- title:
--   G0: card eq
-- statement:
--   The G0 construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageTrivialLevel.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageTrivialLevel.lean#L89-L92

import Mathlib
import Definitions.hex_ac.hex_f8.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFourSq
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Theorems.hex_cc.hex_87.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_card_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.G0
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.G0.card_eq : Fintype.card D.what₂.Tau = Module.finrank D.host.K D.host.E := by sorry
