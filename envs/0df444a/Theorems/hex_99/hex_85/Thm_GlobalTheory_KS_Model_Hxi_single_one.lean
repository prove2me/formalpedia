-- Prove2me | Theorems.hex_99.hex_85.Thm_GlobalTheory_KS_Model_Hxi_single_one
-- name    : GlobalTheory.KS.Model.Hxi_single_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:00.221454+00:00
-- url     : https://prove2.me/theorems/99854211-3242-5e60-818c-d12e0440af17
-- title:
--   Model: Hxi single one
-- statement:
--   The Model construction uses the Hxi single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L43-L47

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

theorem GlobalTheory.KS.Model.Hxi_single_one (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E] {A : Over S} [GrpObj A]
    (act : OActN O A) {B B' : Scheme.{0}} (p : S ⟶ B) (b : B' ⟶ B) (m : ℕ) (k : ℕ) (i : ℤ) :
    Hxi l act p b (Finsupp.single (1 : Matrix (Fin m) (Fin m) O) (1 : E)) k i = ⊤ := by sorry
