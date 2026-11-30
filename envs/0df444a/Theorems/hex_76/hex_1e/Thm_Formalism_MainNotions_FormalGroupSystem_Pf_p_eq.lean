-- Prove2me | Theorems.hex_76.hex_1e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_p_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.p_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:25:32.53537+00:00
-- url     : https://prove2.me/theorems/761e8247-3cf9-51c1-9a97-b6cdd4bb3780
-- title:
--   Pf: p eq
-- statement:
--   The Pf construction uses the p eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ValuationBoundAdd.lean#L138-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ValuationBoundAdd.lean#L138-L144

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.p_eq : ∃ u : X.G.Kf, u ∈ RK X ∧ u⁻¹ ∈ RK X ∧ u ≠ 0 ∧ (p : X.G.Kf) * u = vpK X ^ X.eO := by sorry
