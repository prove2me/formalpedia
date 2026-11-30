-- Prove2me | Theorems.hex_9f.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_natCast_unit
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.natCast_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:18.210348+00:00
-- url     : https://prove2.me/theorems/9f199da0-0c71-52eb-96c1-853fc9024d22
-- title:
--   Pf: nat Cast unit
-- statement:
--   The Pf construction uses the nat Cast unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean#L28-L38

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.natCast_unit (m : ℕ) (hm : ¬ p ∣ m) :
    ∃ w : WW p, (m : K') * algebraMap (K0 p) K' (algebraMap (WW p) (K0 p) w) = 1 := by sorry
