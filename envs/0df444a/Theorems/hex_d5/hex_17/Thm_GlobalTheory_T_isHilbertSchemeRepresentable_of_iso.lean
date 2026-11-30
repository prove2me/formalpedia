-- Prove2me | Theorems.hex_d5.hex_17.Thm_GlobalTheory_T_isHilbertSchemeRepresentable_of_iso
-- name    : GlobalTheory.T.isHilbertSchemeRepresentable_of_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:36.473134+00:00
-- url     : https://prove2.me/theorems/d5173fc2-c8c4-4d94-8796-b28a5995fa1a
-- title:
--   T: is Hilbert Scheme Representable of iso
-- statement:
--   The T construction uses the is Hilbert Scheme Representable of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertSchemeRepresentableOfIsoStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertSchemeRepresentableOfIsoStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertSchemeRepresentableOfIso
import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_76.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertSchemeRepresentableOfIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isHilbertSchemeRepresentable_of_iso : ∀ {S Z S' Z' : Scheme.{0}} (z : Z ⟶ S) (z' : Z' ⟶ S') (eS : S' ≅ S) (eZ : Z' ≅ Z), eZ.hom ≫ z = z' ≫ eS.hom → ∀ r : ℕ, IsHilbRep z' r → IsHilbRep z r := by sorry
