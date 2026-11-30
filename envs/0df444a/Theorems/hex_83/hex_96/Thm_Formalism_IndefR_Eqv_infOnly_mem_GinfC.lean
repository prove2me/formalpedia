-- Prove2me | Theorems.hex_83.hex_96.Thm_Formalism_IndefR_Eqv_infOnly_mem_GinfC
-- name    : Formalism.IndefR.Eqv.infOnly_mem_GinfC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:31:57.728057+00:00
-- url     : https://prove2.me/theorems/839660cd-98e2-4a5f-a9c7-9b728f1bbc8e
-- title:
--   Eqv: inf Only mem Ginf C
-- statement:
--   The Eqv construction uses the inf Only mem Ginf C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean#L248-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean#L248-L248

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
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
variable (V : HSp D)

theorem Formalism.IndefR.Eqv.infOnly_mem_GinfC (h : GA D V) : infOnly D V h ∈ GinfC V := by sorry
