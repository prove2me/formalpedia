-- Prove2me | Theorems.hex_80.hex_a3.Thm_UpperTheory_V_B5_detR_coefMap
-- name    : UpperTheory.V.B5.detR_coefMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:35:38.710101+00:00
-- url     : https://prove2.me/theorems/80a3ee65-6c3d-4990-898d-81bebb140c90
-- title:
--   B5: det R coef Map
-- statement:
--   The B5 construction uses the det R coef Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L109-L111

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

theorem UpperTheory.V.B5.detR_coefMap [Finite Γ] (B : Type) [CommRing B] (c : Γ) (ε : ℤ) (z : MonoidAlgebra ℤ Γ) :
    detR c ε (coefMap B Γ z) = ((detR c ε z : ℤ) : B) := by sorry
