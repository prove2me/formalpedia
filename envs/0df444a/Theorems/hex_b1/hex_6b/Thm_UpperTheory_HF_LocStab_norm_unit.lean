-- Prove2me | Theorems.hex_b1.hex_6b.Thm_UpperTheory_HF_LocStab_norm_unit
-- name    : UpperTheory.HF.LocStab.norm_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:14.825805+00:00
-- url     : https://prove2.me/theorems/b16b8d17-e63f-4961-8065-16e1c4455f38
-- title:
--   Loc Stab: norm unit
-- statement:
--   The Loc Stab construction uses the norm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L46-L49

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.HF.LocStab.norm_unit (c : E →+* PadicAlgCl l) (v : HeightOneSpectrum (𝓞 E))
    (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1) {d : 𝓞 E} (hd : d ∉ v.asIdeal) :
    ‖c (d : E)‖ = 1 := by sorry
