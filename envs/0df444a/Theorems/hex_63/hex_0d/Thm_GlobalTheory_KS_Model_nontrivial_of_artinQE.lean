-- Prove2me | Theorems.hex_63.hex_0d.Thm_GlobalTheory_KS_Model_nontrivial_of_artinQE
-- name    : GlobalTheory.KS.Model.nontrivial_of_artinQE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:04.222917+00:00
-- url     : https://prove2.me/theorems/630d12e9-c3a4-5bb9-88fd-48b689ea64f7
-- title:
--   Model: nontrivial of artin QE
-- statement:
--   The Model construction uses the nontrivial of artin QE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L189-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L189-L202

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

theorem GlobalTheory.KS.Model.nontrivial_of_artinQE (F : Type) [Field F] [Algebra ℚ_[l] F] (h : ArtinQE l F) :
    Nontrivial (HE l F (Spec (CommRingCat.of ℂ)) (0 : ℕ)) := by sorry
