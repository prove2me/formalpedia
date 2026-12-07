-- Prove2me | Theorems.hex_4d.hex_3f.Thm_GlobalTheory_Models_RankZeroFamily_main
-- name    : GlobalTheory.Models.RankZeroFamily.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:44:06.290365+00:00
-- url     : https://prove2.me/theorems/4d3fcae0-f453-5f54-88f3-c07a7313905d
-- title:
--   Rank Zero Family: main
-- statement:
--   The Rank Zero Family construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIsoOfNoTwoTorsion.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIsoOfNoTwoTorsion.lean#L107-L109

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_Models_RankZero_main
import Theorems.hex_b7.hex_a9.Thm_GlobalTheory_RationalIntegralCoordinates_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.RankZeroFamily
open RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {n N : ℕ}

theorem GlobalTheory.Models.RankZeroFamily.main : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n J : ℕ), D.p + D.q = 0 → AuxiliaryInertOddPrime H n → 1 ≤ J → FamCore D (𝟙 (Sp (RZ H n (n ^ J)))) (Inhab.zeroTriple H _) (fun _ => 1) ∧ SiegClause D (𝟙 (Sp (RZ H n (n ^ J)))) (Inhab.zeroTriple H _) (fun _ => 1) ∧ ∀ p : ℕ, p.Prime → p ≠ n → ∃ Ag : SiegelFamily 0 p (n ^ J), SiegRep Ag := by sorry
