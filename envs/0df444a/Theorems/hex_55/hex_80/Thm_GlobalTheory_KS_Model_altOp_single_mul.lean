-- Prove2me | Theorems.hex_55.hex_80.Thm_GlobalTheory_KS_Model_altOp_single_mul
-- name    : GlobalTheory.KS.Model.altOp_single_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:52.23072+00:00
-- url     : https://prove2.me/theorems/55802cb9-f822-55d0-8d89-c10c3abc596d
-- title:
--   Model: alt Op single mul
-- statement:
--   The Model construction uses the alt Op single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L121-L130

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KS
open GlobalTheory.KS.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
variable (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E]

theorem GlobalTheory.KS.Model.altOp_single_mul {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] [Algebra R E]
    (ρ : O →+* Module.End R V) {m : ℕ} (M N : Matrix (Fin m) (Fin m) O) (q : ℕ) :
    altOp ρ (Finsupp.single (M * N) (1 : E)) q =
      altOp ρ (Finsupp.single N (1 : E)) q * altOp ρ (Finsupp.single M (1 : E)) q := by sorry
