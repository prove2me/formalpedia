-- Prove2me | Theorems.hex_94.hex_7b.Thm_GlobalTheory_LatIndexDeg_colon_map_of_injective
-- name    : GlobalTheory.LatIndexDeg.colon_map_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:17.313561+00:00
-- url     : https://prove2.me/theorems/947b2d87-5335-5cdd-b177-424f2f382bec
-- title:
--   Lat Index Deg: colon map of injective
-- statement:
--   The Lat Index Deg construction uses the colon map of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeEqSublatticeDegreeAddLogIndex.lean#L111-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeEqSublatticeDegreeAddLogIndex.lean#L111-L125

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Definitions.hex_00.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeEqSublatticeDegreeAddLogIndex
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.LatIndexDeg
open NumberField IsDedekindDomain ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.FlatCM
open scoped nonZeroDivisors
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {m : ℕ}
omit [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) V]

theorem GlobalTheory.LatIndexDeg.colon_map_of_injective {A B : Type} [AddCommGroup A] [Module (𝓞 K) A] [AddCommGroup B] [Module (𝓞 K) B]
    (f : A →ₗ[𝓞 K] B) (hf : Function.Injective f) (P Q : Submodule (𝓞 K) A) :
    (P.map f).colon ((Q.map f : Submodule (𝓞 K) B) : Set B) = P.colon (Q : Set A) := by sorry
