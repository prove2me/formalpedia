-- Prove2me | Theorems.hex_b9.hex_30.Thm_P2M_GlobalTheory_ProjQuot_eval_Hom_secPull_coord_36c30aed610b
-- name    : P2M_GlobalTheory_ProjQuot_eval_Hom_secPull_coord_36c30aed610b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:37.715443+00:00
-- url     : https://prove2.me/theorems/b930ed34-3ff3-534e-9c72-22dd24919e58
-- title:
--   P2 M Global Theory Proj Quot eval Hom sec Pull coord 36c30aed610b: P2 M Global Theory Proj Quot eval Hom sec Pull coord 36c30aed610b
-- statement:
--   The P2 M Global Theory Proj Quot eval Hom sec Pull coord 36c30aed610b construction uses the P2 M Global Theory Proj Quot eval Hom sec Pull coord 36c30aed610b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsHomogeneousXPowMulAddXPowMul.lean#L140-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsHomogeneousXPowMulAddXPowMul.lean#L140-L158

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ProjQuot
open MvPolynomial GlobalTheory.ProjSpace GlobalTheory.ThickeningDetermines
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {n : ℕ}

theorem P2M_GlobalTheory_ProjQuot_eval_Hom_secPull_coord_36c30aed610b {Y : Scheme.{0}} (φ : Y ⟶ PSpace R n) (k : PUnit → Fin (n + 1))
    (F : MvPolynomial (Fin (n + 1)) R) :
    eval₂Hom (cst (φ ≫ PSpace.str R n) (((O1 R n).pull φ).U k))
        (fun j => (Cartier.secPull (coord R n j) φ).f k) F =
      resG Y (Cartier.pull_U (O1 R n) φ k).le
        ((φ.app (chart R n (k ⟨⟩))).hom (aeval (ratio R n (k ⟨⟩)) F)) := by sorry

alias «GlobalTheory».«ProjQuot».«eval₂Hom_secPull_coord» := P2M_GlobalTheory_ProjQuot_eval_Hom_secPull_coord_36c30aed610b
