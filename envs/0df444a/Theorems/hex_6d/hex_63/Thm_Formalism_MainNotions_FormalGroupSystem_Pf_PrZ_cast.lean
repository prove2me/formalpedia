-- Prove2me | Theorems.hex_6d.hex_63.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PrZ_cast
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.PrZ_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:57.279183+00:00
-- url     : https://prove2.me/theorems/6d63dfbe-0f38-5131-bebe-48942ce2868e
-- title:
--   Pf: Pr Z cast
-- statement:
--   The Pf construction uses the Pr Z cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean#L91-L101

import Definitions.hex_2b.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_YEPEComm
import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.PrZ_cast (v : X.Pl) (j : ℕ) :
    ((PrZ X.t X.G.P.r (X.G.P.lam0 v) (X.w v) j : ℤ) : ℝ) = X.Conclusion₂ v j := by sorry
