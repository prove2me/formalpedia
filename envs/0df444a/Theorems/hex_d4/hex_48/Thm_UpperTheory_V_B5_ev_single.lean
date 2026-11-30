-- Prove2me | Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
-- name    : UpperTheory.V.B5.ev_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:30.468678+00:00
-- url     : https://prove2.me/theorems/d44899af-472f-4562-81de-d0fc2e6ca851
-- title:
--   B5: ev single
-- statement:
--   The B5 construction uses the ev single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L131-L133

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable {Γ : Type} [CommGroup Γ]

theorem UpperTheory.V.B5.ev_single (A : Type) [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] (χ : Γ →* Ωˣ) (g : Γ) (s : A) :
    ev A χ (MonoidAlgebra.single g s) = algebraMap A Ω s * ((χ g : Ωˣ) : Ω) := by sorry
