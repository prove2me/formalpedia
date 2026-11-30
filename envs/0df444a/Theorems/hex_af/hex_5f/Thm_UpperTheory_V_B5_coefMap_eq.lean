-- Prove2me | Theorems.hex_af.hex_5f.Thm_UpperTheory_V_B5_coefMap_eq
-- name    : UpperTheory.V.B5.coefMap_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:48.373796+00:00
-- url     : https://prove2.me/theorems/af5fc5e9-03a8-4805-9ba9-616ee98335d4
-- title:
--   B5: coef Map eq
-- statement:
--   The B5 construction uses the coef Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L98-L103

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

theorem UpperTheory.V.B5.coefMap_eq (B : Type) [CommRing B] : coefMap B Γ = MonoidAlgebra.mapRingHom Γ (Int.castRingHom B) := by sorry
