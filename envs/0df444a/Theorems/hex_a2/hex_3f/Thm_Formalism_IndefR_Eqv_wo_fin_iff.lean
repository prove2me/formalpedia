-- Prove2me | Theorems.hex_a2.hex_3f.Thm_Formalism_IndefR_Eqv_wo_fin_iff
-- name    : Formalism.IndefR.Eqv.wo_fin_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:59.945111+00:00
-- url     : https://prove2.me/theorems/a23f8605-1091-5d78-9fa4-9c9fc1444633
-- title:
--   Eqv: wo fin iff
-- statement:
--   The Eqv construction uses the wo fin iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHSmulRight.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHSmulRight.lean#L81-L88

import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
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
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}

theorem Formalism.IndefR.Eqv.wo_fin_iff (w : WO S T) : w.map (infPart D) = 0 ↔ eFin D • w = w := by sorry
