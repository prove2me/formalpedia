-- Prove2me | Theorems.hex_c4.hex_80.Thm_UpperTheory_V_B5_coeff_coefMap
-- name    : UpperTheory.V.B5.coeff_coefMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:15:12.432397+00:00
-- url     : https://prove2.me/theorems/c480507a-7f5c-409a-95e2-bfcbf0560927
-- title:
--   B5: coeff coef Map
-- statement:
--   The B5 construction uses the coeff coef Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L105-L107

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
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}

theorem UpperTheory.V.B5.coeff_coefMap (B : Type) [CommRing B] (z : MonoidAlgebra ℤ Γ) (g : Γ) :
    (coefMap B Γ z).coeff g = ((z.coeff g : ℤ) : B) := by sorry
