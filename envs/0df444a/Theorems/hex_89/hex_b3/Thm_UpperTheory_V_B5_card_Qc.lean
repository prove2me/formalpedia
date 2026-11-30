-- Prove2me | Theorems.hex_89.hex_b3.Thm_UpperTheory_V_B5_card_Qc
-- name    : UpperTheory.V.B5.card_Qc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:15:29.945344+00:00
-- url     : https://prove2.me/theorems/89b3dc54-689c-4f8f-a1cc-4eb8c1dd7b33
-- title:
--   B5: card Qc
-- statement:
--   The B5 construction uses the card Qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L72-L76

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

theorem UpperTheory.V.B5.card_Qc [Finite Γ] {c : Γ} (h2 : c * c = 1) (h1 : c ≠ 1) : Nat.card Γ = 2 * Fintype.card (Qc c) := by sorry
