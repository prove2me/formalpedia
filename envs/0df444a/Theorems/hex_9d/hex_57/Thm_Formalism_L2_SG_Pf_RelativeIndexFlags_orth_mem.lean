-- Prove2me | Theorems.hex_9d.hex_57.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_orth_mem
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.orth_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:35:09.329931+00:00
-- url     : https://prove2.me/theorems/9d57984c-f130-4e3a-b0b6-9850cca7f760
-- title:
--   Relative Index Flags: orth mem
-- statement:
--   The Relative Index Flags construction uses the orth mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/XflagEqMap.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/XflagEqMap.lean#L51-L63

import Mathlib
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ}
variable {T' : E} {F₁ F₂ : LFlag S r T'} {g : S.V ≃ₗ[E] S.V}

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.orth_mem (hfr : ∀ a, frame F₂ a = g (frame F₁ a)) (hiso : g ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (y : S.V) : y ∈ orth S (Xsp F₂) ↔ g.symm y ∈ orth S (Xsp F₁) := by sorry
