-- Prove2me | Theorems.hex_ac.hex_64.Thm_GlobalTheory_PushInv_gm_lpow
-- name    : GlobalTheory.PushInv.gm_lpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:42:55.121996+00:00
-- url     : https://prove2.me/theorems/ac641278-32ef-537e-afe1-682b80aa5d4d
-- title:
--   Push Inv: gm lpow
-- statement:
--   The Push Inv construction uses the gm lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsNonvanishing.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsNonvanishing.lean#L56-L61

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.PushInv
open LBGerm
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)

theorem GlobalTheory.PushInv.gm_lpow (T : Over S) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) (i j : Fin 1 → L.ι)
    (hi : r z ∈ (LPow A L (1 : ℕ) T).U i) (hj : r z ∈ (LPow A L (1 : ℕ) T).U j) :
    gm r z ((LPow A L (1 : ℕ) T).U i ⊓ (LPow A L (1 : ℕ) T).U j) ((LPow A L (1 : ℕ) T).g i j) =
      gm (r ≫ (snd T A).left) z (L.U (i 0) ⊓ L.U (j 0)) (L.g (i 0) (j 0)) := by sorry
