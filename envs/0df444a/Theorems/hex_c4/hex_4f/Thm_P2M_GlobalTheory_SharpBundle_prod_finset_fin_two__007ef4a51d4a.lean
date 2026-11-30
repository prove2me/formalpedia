-- Prove2me | Theorems.hex_c4.hex_4f.Thm_P2M_GlobalTheory_SharpBundle_prod_finset_fin_two__007ef4a51d4a
-- name    : P2M_GlobalTheory_SharpBundle_prod_finset_fin_two__007ef4a51d4a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:14.974599+00:00
-- url     : https://prove2.me/theorems/c44f5b6f-46ab-5af5-a645-4384df1cee58
-- title:
--   P2 M Global Theory Sharp Bundle prod finset fin two  007ef4a51d4a: P2 M Global Theory Sharp Bundle prod finset fin two  007ef4a51d4a
-- statement:
--   The P2 M Global Theory Sharp Bundle prod finset fin two  007ef4a51d4a construction uses the P2 M Global Theory Sharp Bundle prod finset fin two  007ef4a51d4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LbIsoLinCombLamOfAppellHumbert.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LbIsoLinCombLamOfAppellHumbert.lean#L110-L116

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoLinCombLamOfAppellHumbert
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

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
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory
open GlobalTheory.SharpBundle
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
variable {u} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}

theorem P2M_GlobalTheory_SharpBundle_prod_finset_fin_two__007ef4a51d4a (f : Finset (Fin 2) → ℂ) :
    ∏ I : ULift.{0} (Finset (Fin 2)), f I.down = f ∅ * f {0} * f {1} * f {0, 1} := by sorry

alias «GlobalTheory».«SharpBundle».«prod_finset_fin_two'» := P2M_GlobalTheory_SharpBundle_prod_finset_fin_two__007ef4a51d4a
