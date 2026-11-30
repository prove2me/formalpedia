-- Prove2me | Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
-- name    : GlobalTheory.TameInertiaGen.exists_tameGenAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:57:14.065297+00:00
-- url     : https://prove2.me/theorems/dae50e21-ef11-5155-880c-f2cbb37f72df
-- title:
--   Tame Inertia Gen: exists tame Gen At
-- statement:
--   The Tame Inertia Gen construction uses the exists tame Gen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L264-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L264-L266

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen

theorem GlobalTheory.TameInertiaGen.exists_tameGenAt : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A v → ∃ γ : G E Ω, TameGenAt A γ := by sorry
