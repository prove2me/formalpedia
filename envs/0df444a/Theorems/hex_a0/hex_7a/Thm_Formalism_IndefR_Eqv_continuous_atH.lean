-- Prove2me | Theorems.hex_a0.hex_7a.Thm_Formalism_IndefR_Eqv_continuous_atH
-- name    : Formalism.IndefR.Eqv.continuous_atH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:50:51.053221+00:00
-- url     : https://prove2.me/theorems/a07a6ded-fda4-46aa-b541-93a1b203cb59
-- title:
--   Eqv: continuous at H
-- statement:
--   The Eqv construction uses the continuous at H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean#L79-L87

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

theorem Formalism.IndefR.Eqv.continuous_atH (τ : D.what₂.Tau) :
    Continuous fun u : {g : Matrix (Fin V.rank) (Fin V.rank) ℂ // gᴴ * gramAt D V τ * g = gramAt D V τ} =>
      atH D V τ u.1 u.2 := by sorry
