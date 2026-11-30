-- Prove2me | Theorems.hex_c7.hex_88.Thm_GlobalTheory_T_exists_isDPMorphism_of_flat_algebra
-- name    : GlobalTheory.T.exists_isDPMorphism_of_flat_algebra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:06:30.000572+00:00
-- url     : https://prove2.me/theorems/c788f39f-7b70-5b06-8d70-8216ec558430
-- title:
--   T: exists is DPMorphism of flat algebra
-- statement:
--   The T construction uses the exists is DPMorphism of flat algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDPMorphismOfFlatAlgebraStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDPMorphismOfFlatAlgebraStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ff.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPMorphismOfFlatAlgebra
import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_f8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPMorphismOfFlatAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isDPMorphism_of_flat_algebra : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R) (κ : DividedPowers I), ∃ δ : DividedPowers (I.map (algebraMap R A)), IsDPMorphism κ δ (algebraMap R A) := by sorry
