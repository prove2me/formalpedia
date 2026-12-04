-- Prove2me | Theorems.hex_5c.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classItemsAt_zero
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classItemsAt_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:40.352375+00:00
-- url     : https://prove2.me/theorems/5c9eb7ef-383f-5a08-91e8-634301785783
-- title:
--   Genus Mass Volumes: class Items At zero
-- statement:
--   The Genus Mass Volumes construction uses the class Items At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L98-L99

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classItemsAt_zero (D : D7) : ClassItemsAt D 0 := by sorry
