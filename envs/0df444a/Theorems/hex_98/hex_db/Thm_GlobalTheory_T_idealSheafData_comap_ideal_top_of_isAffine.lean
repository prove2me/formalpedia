-- Prove2me | Theorems.hex_98.hex_db.Thm_GlobalTheory_T_idealSheafData_comap_ideal_top_of_isAffine
-- name    : GlobalTheory.T.idealSheafData_comap_ideal_top_of_isAffine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:10:27.991383+00:00
-- url     : https://prove2.me/theorems/98db6aa1-198e-5ea9-b37f-26b00a0cfbfc
-- title:
--   T: ideal Sheaf Data comap ideal top of is Affine
-- statement:
--   The T construction uses the ideal Sheaf Data comap ideal top of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafDataComapIdealTopOfIsAffineStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafDataComapIdealTopOfIsAffineStatement.lean#L6-L7

import Mathlib
import Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataComapIdealTopOfIsAffine
import Mathlib
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataComapIdealTopOfIsAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idealSheafData_comap_ideal_top_of_isAffine : ∀ (X Y : Scheme.{0}) [IsAffine X] [IsAffine Y] (f : X ⟶ Y) (J : Y.IdealSheafData), (J.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.map f.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top Y⟩) := by sorry
