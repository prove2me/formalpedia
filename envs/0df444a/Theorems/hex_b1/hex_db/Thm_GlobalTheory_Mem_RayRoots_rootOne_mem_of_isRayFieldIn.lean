-- Prove2me | Theorems.hex_b1.hex_db.Thm_GlobalTheory_Mem_RayRoots_rootOne_mem_of_isRayFieldIn
-- name    : GlobalTheory.Mem.RayRoots.rootOne_mem_of_isRayFieldIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:06:55.307483+00:00
-- url     : https://prove2.me/theorems/b1db6488-4186-5d9e-b3a3-74c09a3f3ead
-- title:
--   Ray Roots: root One mem of is Ray Field In
-- statement:
--   The Ray Roots construction uses the root One mem of is Ray Field In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootOneMemOfIsRayFieldIn.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootOneMemOfIsRayFieldIn.lean#L12-L14

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Definitions.hex_60.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOneMemOfIsRayFieldIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayRoots

theorem GlobalTheory.Mem.RayRoots.rootOne_mem_of_isRayFieldIn : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (φ : E →+* ℂ)
    (N n : ℕ) (M : IntermediateField ℚ ℂ), N ≠ 0 → n ∣ N → IsRayFieldIn φ (natIdeal E N) M → rootOne n ∈ M := by sorry
