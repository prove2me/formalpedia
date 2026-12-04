-- Prove2me | Theorems.hex_99.hex_73.Thm_Formalism_IndefR_Fin_bdd_of_periodic
-- name    : Formalism.IndefR.Fin.bdd_of_periodic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:08:09.706293+00:00
-- url     : https://prove2.me/theorems/99736115-0f5c-5433-b3ea-ec135ccb436c
-- title:
--   Fin: bdd of periodic
-- statement:
--   The Fin construction uses the bdd of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L113-L120

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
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
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)

theorem Formalism.IndefR.Fin.bdd_of_periodic {E' : Type*} [NormedAddCommGroup E'] (g : MO S T → E') (hg : Continuous g)
    (hp : ∀ a z, ‖g (ratW T S a + z)‖ = ‖g z‖) : ∃ C, ∀ z, ‖g z‖ ≤ C := by sorry
