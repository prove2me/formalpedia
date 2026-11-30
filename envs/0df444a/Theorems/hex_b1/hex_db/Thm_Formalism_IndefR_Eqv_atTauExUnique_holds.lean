-- Prove2me | Theorems.hex_b1.hex_db.Thm_Formalism_IndefR_Eqv_atTauExUnique_holds
-- name    : Formalism.IndefR.Eqv.atTauExUnique_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:13:55.613155+00:00
-- url     : https://prove2.me/theorems/b1db8f2b-c1da-5ca9-8660-6a4620dcaa5b
-- title:
--   Eqv: at Tau Ex Unique holds
-- statement:
--   The Eqv construction uses the at Tau Ex Unique holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AtTauExUniqueHolds.lean#L294-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AtTauExUniqueHolds.lean#L294-L299

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)

theorem Formalism.IndefR.Eqv.atTauExUnique_holds : AtTauExUnique D := by sorry
