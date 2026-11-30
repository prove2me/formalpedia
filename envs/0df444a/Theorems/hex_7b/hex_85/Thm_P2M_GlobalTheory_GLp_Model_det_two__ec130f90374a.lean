-- Prove2me | Theorems.hex_7b.hex_85.Thm_P2M_GlobalTheory_GLp_Model_det_two__ec130f90374a
-- name    : P2M_GlobalTheory_GLp_Model_det_two__ec130f90374a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:36:35.867929+00:00
-- url     : https://prove2.me/theorems/7b85686c-8539-5c6e-a5b8-b12c5246578c
-- title:
--   P2 M Global Theory GLp Model det two  ec130f90374a: P2 M Global Theory GLp Model det two  ec130f90374a
-- statement:
--   The P2 M Global Theory GLp Model det two  ec130f90374a construction uses the P2 M Global Theory GLp Model det two  ec130f90374a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PadicIntGLSmulMemPrincipalCongruenceFixed.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PadicIntGLSmulMemPrincipalCongruenceFixed.lean#L147-L150

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Model
open Polynomial GlobalTheory.GLq GlobalTheory.GLp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem P2M_GlobalTheory_GLp_Model_det_two__ec130f90374a {R : Type} [CommRing R] (y : GL (Fin 2) R) (h : (y : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ((Matrix.GeneralLinearGroup.det y : Rˣ) : R) =
      (y : Matrix (Fin 2) (Fin 2) R) 0 0 * (y : Matrix (Fin 2) (Fin 2) R) 1 1 := by sorry

alias «GlobalTheory».«GLp».«Model».«det_two'» := P2M_GlobalTheory_GLp_Model_det_two__ec130f90374a
