-- Prove2me | Theorems.hex_7c.hex_73.Thm_GlobalTheory_SymplecticOrbit_form_J
-- name    : GlobalTheory.SymplecticOrbit.form_J
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:27.402981+00:00
-- url     : https://prove2.me/theorems/7c7328e4-be33-46aa-90cd-e461ddf57f3a
-- title:
--   Symplectic Orbit: form J
-- statement:
--   The Symplectic Orbit construction uses the form J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L64-L67

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}

theorem GlobalTheory.SymplecticOrbit.form_J (a b c d : Fin g → ℂ) :
    Sum.elim a b ⬝ᵥ (J (Fin g) ℂ *ᵥ Sum.elim c d) = b ⬝ᵥ c - a ⬝ᵥ d := by sorry
