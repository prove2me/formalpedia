-- Prove2me | Theorems.hex_a5.hex_04.Thm_Formalism_IndefR_Eqv_ioUniqueAt_holds
-- name    : Formalism.IndefR.Eqv.ioUniqueAt_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:54.10876+00:00
-- url     : https://prove2.me/theorems/a5044c7b-ab7e-50e0-9a1e-46f3e0380d77
-- title:
--   Eqv: io Unique At holds
-- statement:
--   The Eqv construction uses the io Unique At holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IoUniq.lean#L91-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IoUniq.lean#L91-L131

import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_d7.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IoUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical

theorem Formalism.IndefR.Eqv.ioUniqueAt_holds (D : D7) : IoUniqueAt D := by sorry
