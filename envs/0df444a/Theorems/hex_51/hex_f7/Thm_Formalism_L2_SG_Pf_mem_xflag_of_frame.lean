-- Prove2me | Theorems.hex_51.hex_f7.Thm_Formalism_L2_SG_Pf_mem_xflag_of_frame
-- name    : Formalism.L2.SG.Pf.mem_xflag_of_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:09:48.648055+00:00
-- url     : https://prove2.me/theorems/51f78504-d0f0-42fe-b56c-681ed73398c7
-- title:
--   Pf: mem xflag of frame
-- statement:
--   The Pf construction uses the mem xflag of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L158-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L158-L175

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.mem_xflag_of_frame {T₁ T₂ : E} {F₁ : LFlag S r T₁} {F₂ : LFlag S r T₂} {γ : S.V ≃ₗ[E] S.V}
    (hF : ∀ a, frame F₂ a = γ (frame F₁ a)) (j : ℕ) (x : S.V) :
    x ∈ Xflag F₂ j ↔ γ.symm x ∈ Xflag F₁ j := by sorry
