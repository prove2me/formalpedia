-- Prove2me | Theorems.hex_b0.hex_be.Thm_PI_RepsIndep_Tr_Zhat_mapF
-- name    : PI.RepsIndep.Tr.Zhat_mapF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:24:47.491838+00:00
-- url     : https://prove2.me/theorems/b0bee118-d419-528c-bfcb-1f959e3e1994
-- title:
--   Tr: Zhat map F
-- statement:
--   The Tr construction uses the Zhat map F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L168-L173

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ}

theorem PI.RepsIndep.Tr.Zhat_mapF {T T' : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : FlagG S r T)
    (F' : FlagG S r T') : Zhat (mapF γ hγ F) (mapF γ hγ F') = Zhat F F' := by sorry
