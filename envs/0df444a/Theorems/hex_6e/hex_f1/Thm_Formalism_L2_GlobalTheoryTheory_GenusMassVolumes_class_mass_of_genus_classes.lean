-- Prove2me | Theorems.hex_6e.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_class_mass_of_genus_classes
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.class_mass_of_genus_classes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:34:30.852601+00:00
-- url     : https://prove2.me/theorems/6ef19c42-df1c-5cb7-93a4-893eb796c247
-- title:
--   Genus Mass Volumes: class mass of genus classes
-- statement:
--   The Genus Mass Volumes construction uses the class mass of genus classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassItems.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassItems.lean#L37-L41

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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.class_mass_of_genus_classes (hM : PI.UJClassMass2.UJClassMass) (D : D7) : ClassMass D := by sorry
