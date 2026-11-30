-- Prove2me | Theorems.hex_c6.hex_d6.Thm_GlobalTheory_LevNorm_PlaceSys_gU_mapMatrix_smul
-- name    : GlobalTheory.LevNorm.PlaceSys.gU_mapMatrix_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:47:05.411834+00:00
-- url     : https://prove2.me/theorems/c6d62a90-b9be-5662-b772-6cfafd17a0d4
-- title:
--   Place Sys: g U map Matrix smul
-- statement:
--   The Place Sys construction uses the g U map Matrix smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L39-L41

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys

theorem GlobalTheory.LevNorm.PlaceSys.gU_mapMatrix_smul {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ} (w : A)
    (M : Matrix (Fin n) (Fin n) A) : φ.mapMatrix (w • M) = φ w • φ.mapMatrix M := by sorry
