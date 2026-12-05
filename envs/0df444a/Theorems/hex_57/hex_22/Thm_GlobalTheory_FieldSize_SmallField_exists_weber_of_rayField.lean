-- Prove2me | Theorems.hex_57.hex_22.Thm_GlobalTheory_FieldSize_SmallField_exists_weber_of_rayField
-- name    : GlobalTheory.FieldSize.SmallField.exists_weber_of_rayField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:10.799879+00:00
-- url     : https://prove2.me/theorems/57224868-298b-5e8c-b7e7-28ee3ed2b67c
-- title:
--   Small Field: exists weber of ray Field
-- statement:
--   The Small Field construction uses the exists weber of ray Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsRayIntermediateField.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsRayIntermediateField.lean#L31-L54

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayFieldStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.SmallField

theorem GlobalTheory.FieldSize.SmallField.exists_weber_of_rayField (hR : GlobalTheory.NT.RayField) (K : IntermediateField ℚ ℂ) [NumberField K] [IsTotallyComplex K]
    (h2 : Module.finrank ℚ K = 2) (hd : discr K < -4) (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) :
    ∃ W : IntermediateField ℚ ℂ, Sz W (7 + 3 / 2 * Real.log |(discr K : ℝ)| + 3 * Real.log n)
        (7 + 3 / 2 * Real.log |(discr K : ℝ)| + 3 * Real.log n) ∧
      ∀ L : PeriodPair, (∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z) → weberSet L n ⊆ W := by sorry
