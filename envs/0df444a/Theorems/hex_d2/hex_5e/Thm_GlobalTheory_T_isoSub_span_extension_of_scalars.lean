-- Prove2me | Theorems.hex_d2.hex_5e.Thm_GlobalTheory_T_isoSub_span_extension_of_scalars
-- name    : GlobalTheory.T.isoSub_span_extension_of_scalars
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:07:59.439224+00:00
-- url     : https://prove2.me/theorems/d25e5000-f962-5cc8-8689-c2b65155c383
-- title:
--   T: iso Sub span extension of scalars
-- statement:
--   The T construction uses the iso Sub span extension of scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsoSubSpanExtensionOfScalarsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsoSubSpanExtensionOfScalarsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSubSpanExtensionOfScalars
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSubSpanExtensionOfScalarsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isoSub_span_extension_of_scalars : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k) (W₁ W₂ : Submodule k (Fin a → k)), IsInv ρ W₁ → IsInv ρ W₂ → IsoSub ρ W₁ W₂ → IsoSub (mapRep f ρ) (Submodule.span L ((fun v => f ∘ v) '' (W₁ : Set (Fin a → k)))) (Submodule.span L ((fun v => f ∘ v) '' (W₂ : Set (Fin a → k)))) := by sorry
