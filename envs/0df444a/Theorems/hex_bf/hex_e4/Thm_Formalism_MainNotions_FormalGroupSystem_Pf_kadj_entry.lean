-- Prove2me | Theorems.hex_bf.hex_e4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kadj_entry
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.kadj_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:18.277815+00:00
-- url     : https://prove2.me/theorems/bfe45661-4dd4-55ab-a8ea-92d75bf8cd94
-- title:
--   Pf: kadj entry
-- statement:
--   The Pf construction uses the kadj entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CoupledSumOfEntries.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CoupledSumOfEntries.lean#L125-L138

import Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
variable {Y}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.kadj_entry (D : Formalism.BasicNotions.D7) (h5b : MinkowskiCounting D X Y) (h6 : adm6 D X Y) (j : ℕ) (hj : j < X.mm) :
    KAdj Y j {La // La ∈ Y.Rep j} Unit (fun x => X.stab j x.1) (fun x _ => x.1) := by sorry
