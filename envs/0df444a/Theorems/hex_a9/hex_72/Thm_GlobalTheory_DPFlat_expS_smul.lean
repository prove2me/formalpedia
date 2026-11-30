-- Prove2me | Theorems.hex_a9.hex_72.Thm_GlobalTheory_DPFlat_expS_smul
-- name    : GlobalTheory.DPFlat.expS_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:43:02.381025+00:00
-- url     : https://prove2.me/theorems/a9728727-12e3-5ca0-9f64-46839f01ab55
-- title:
--   DPFlat: exp S smul
-- statement:
--   The DPFlat construction uses the exp S smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDPMorphismOfFlatAlgebra.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDPMorphismOfFlatAlgebra.lean#L44-L48

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_3c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGeneratorsStatement
import Definitions.hex_ff.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPMorphismOfFlatAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.DPFlat
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R} (κ : DividedPowers I)

theorem GlobalTheory.DPFlat.expS_smul {z : R} (hz : z ∈ I) (a : R) (y : A) :
    expS κ z (algebraMap R A a * y) = expS κ (a * z) y := by sorry
