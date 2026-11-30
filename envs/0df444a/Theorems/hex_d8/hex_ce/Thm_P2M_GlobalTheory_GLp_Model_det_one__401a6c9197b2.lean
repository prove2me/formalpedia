-- Prove2me | Theorems.hex_d8.hex_ce.Thm_P2M_GlobalTheory_GLp_Model_det_one__401a6c9197b2
-- name    : P2M_GlobalTheory_GLp_Model_det_one__401a6c9197b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:19:35.995005+00:00
-- url     : https://prove2.me/theorems/d8ce3886-233c-4e8b-974a-27ad4fb454c9
-- title:
--   P2 M Global Theory GLp Model det one  401a6c9197b2: P2 M Global Theory GLp Model det one  401a6c9197b2
-- statement:
--   The P2 M Global Theory GLp Model det one  401a6c9197b2 construction uses the P2 M Global Theory GLp Model det one  401a6c9197b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PadicIntGLSmulMemPrincipalCongruenceFixed.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PadicIntGLSmulMemPrincipalCongruenceFixed.lean#L143-L145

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

theorem P2M_GlobalTheory_GLp_Model_det_one__401a6c9197b2 {R : Type} [CommRing R] (y : GL (Fin 1) R) :
    ((Matrix.GeneralLinearGroup.det y : Rˣ) : R) = (y : Matrix (Fin 1) (Fin 1) R) 0 0 := by sorry

alias «GlobalTheory».«GLp».«Model».«det_one'» := P2M_GlobalTheory_GLp_Model_det_one__401a6c9197b2
