-- Prove2me | Theorems.hex_82.hex_31.Thm_Formalism_IndefR_Eqv_continuous_psiT
-- name    : Formalism.IndefR.Eqv.continuous_psiT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:30:18.923616+00:00
-- url     : https://prove2.me/theorems/823139aa-17ef-554d-b899-e54e321b89f6
-- title:
--   Eqv: continuous psi T
-- statement:
--   The Eqv construction uses the continuous psi T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousPsiT.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousPsiT.lean#L53-L68

import Definitions.hex_1b.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FatouOm
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_5b.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousPsiT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.continuous_psiT (τ : D.what₂.Tau) : Continuous (psiT D τ) := by sorry
