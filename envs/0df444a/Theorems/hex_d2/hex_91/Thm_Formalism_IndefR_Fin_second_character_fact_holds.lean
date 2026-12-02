-- Prove2me | Theorems.hex_d2.hex_91.Thm_Formalism_IndefR_Fin_second_character_fact_holds
-- name    : Formalism.IndefR.Fin.second_character_fact_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:46.592008+00:00
-- url     : https://prove2.me/theorems/d291f3dd-1dd6-55f3-9206-844bf5d516e6
-- title:
--   Fin: second character fact holds
-- statement:
--   The Fin construction uses the second character fact holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L325-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L325-L325

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin

theorem Formalism.IndefR.Fin.second_character_fact_holds (D : Formalism.BasicNotions.D7) : Formalism.IndefR.InjectiveDecompositionAction.SecondCharacterFact D := by sorry
