-- Prove2me | Theorems.hex_51.hex_c9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ThZ_mul
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ThZ_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:35.579129+00:00
-- url     : https://prove2.me/theorems/51c9d673-ebfe-5fd5-af7f-8b30a16c2bc3
-- title:
--   Pf: Th Z mul
-- statement:
--   The Pf construction uses the Th Z mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean#L70-L73

import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_06.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelExpansionOfRestrictions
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
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ThZ_mul {n' r0 r1 : ℕ} (B : OmBasis p n') (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K')
    (f g : MvPowerSeries (Eidx n' r0 r1 ⊕ Eidx n' r0 r1) K') :
    ThZ B K' vp (f * g) = ThZ B K' vp f * ThZ B K' vp g := by sorry
