-- Prove2me | Theorems.hex_85.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classItemsAt_of_UJ
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classItemsAt_of_UJ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:41:21.209707+00:00
-- url     : https://prove2.me/theorems/85876780-efc5-5ad0-94a1-6bb6587c5828
-- title:
--   Genus Mass Volumes: class Items At of UJ
-- statement:
--   The Genus Mass Volumes construction uses the class Items At of UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassItems.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassItems.lean#L78-L80

import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_49.hex_ce.Def_Formalism_PeriodIntegrals_MassRankOne
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classItemsAt_of_UJ (hM : PI.UJClassMass2.UJClassMass) (D : D7) (n : ℕ) (hG : GenusMassAt D n) :
    ClassItemsAt D n := by sorry
