-- Prove2me | Theorems.hex_50.hex_b2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restEnt_of_rest
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.restEnt_of_rest
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:26:01.418641+00:00
-- url     : https://prove2.me/theorems/50b269ab-e768-55d0-85f8-026b706fd52e
-- title:
--   Pf: rest Ent of rest
-- statement:
--   The Pf construction uses the rest Ent of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean#L66-L73

import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}
variable (X Y)
variable {X Y}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.restEnt_of_rest (D : Formalism.BasicNotions.D7) (hP : RestPlaces X Y D) (h2 : PlacewiseLowerBoundEvenShift X Y D) (hB : RestBU X Y D)
    (hA : admitted D X Y) : EntCondition X Y := by sorry
