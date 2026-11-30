-- Prove2me | Theorems.hex_6c.hex_cb.Thm_Formalism_L2_SG_Pf_Apart_le_Xplus
-- name    : Formalism.L2.SG.Pf.Apart_le_Xplus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:49.980065+00:00
-- url     : https://prove2.me/theorems/6ccb4cda-2fd9-59bf-b6ae-77cf1dbe01ab
-- title:
--   Pf: Apart le Xplus
-- statement:
--   The Pf construction uses the Apart le Xplus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L682-L688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L682-L688

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.Pf.Apart_le_Xplus {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} (hL : IsLift Λ F) (v : S.V)
    (hv : v ∈ Apart Λ F) : v ∈ Xsp F ⊔ Submodule.span E {F.fl.z} := by sorry
