-- Prove2me | Theorems.hex_c1.hex_02.Thm_UpperTheory_V_B5_exists_linearEquiv_quotientByOrderTwo_coords
-- name    : UpperTheory.V.B5.exists_linearEquiv_quotientByOrderTwo_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:02.111678+00:00
-- url     : https://prove2.me/theorems/c102b02d-c32b-4a81-8664-6006e548c986
-- title:
--   B5: exists linear Equiv quotient By Order Two coords
-- statement:
--   The B5 construction uses the exists linear Equiv quotient By Order Two coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/ExistsLinearEquivQuotientByOrderTwoCoords.lean#L6-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/ExistsLinearEquivQuotientByOrderTwoCoords.lean#L6-L57

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_08.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemSpanOrderTwoRelationIffCoordsEqZero
import Definitions.hex_c6.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_ExistsLinearEquivQuotientByOrderTwoCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.exists_linearEquiv_quotientByOrderTwo_coords :
    ∀ {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∃ e : Rq A c ε ≃ₗ[A] (Qc c → A), ∀ w : MonoidAlgebra A Γ, e (cls A c ε w) = coord c ε w := by sorry
