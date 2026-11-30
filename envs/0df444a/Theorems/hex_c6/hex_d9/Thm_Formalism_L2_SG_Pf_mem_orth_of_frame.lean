-- Prove2me | Theorems.hex_c6.hex_d9.Thm_Formalism_L2_SG_Pf_mem_orth_of_frame
-- name    : Formalism.L2.SG.Pf.mem_orth_of_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:57:26.61534+00:00
-- url     : https://prove2.me/theorems/c6d90505-2ee2-5a6e-bbd0-2b6257997f37
-- title:
--   Pf: mem orth of frame
-- statement:
--   The Pf construction uses the mem orth of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L183-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L183-L195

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

theorem Formalism.L2.SG.Pf.mem_orth_of_frame {T₁ T₂ : E} {F₁ : LFlag S r T₁} {F₂ : LFlag S r T₂} {γ : S.V ≃ₗ[E] S.V}
    (hF : ∀ a, frame F₂ a = γ (frame F₁ a)) (hγ : ∀ x y, S.hT (γ x) (γ y) = S.hT x y) (x : S.V) :
    x ∈ orth S (Xsp F₂) ↔ γ.symm x ∈ orth S (Xsp F₁) := by sorry
