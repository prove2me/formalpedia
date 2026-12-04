-- Prove2me | Theorems.hex_98.hex_e2.Thm_GlobalTheory_ClosedPts_exists_pull
-- name    : GlobalTheory.ClosedPts.exists_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:50:45.04657+00:00
-- url     : https://prove2.me/theorems/98e28bd9-a2a2-5c32-8736-5ba9efdd924e
-- title:
--   Closed Pts: exists pull
-- statement:
--   The Closed Pts construction uses the exists pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/VeryDenseClosedPointObjectsOfMinimalPrimes.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/VeryDenseClosedPointObjectsOfMinimalPrimes.lean#L84-L96

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescentStatement
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_48.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DescendToThetaConstantFieldStatement
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_06.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectOverCompleteDvrSpecialisationStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_53.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimes
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull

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
open GlobalTheory.ZM
open GlobalTheory
open GlobalTheory.ClosedPts

theorem GlobalTheory.ClosedPts.exists_pull (h2 : Out.Laws2) {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
    (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ : ℕ) {A B : Type} [CommRing A] [CommRing B] (e : A →+* B)
    {s : Sp A ⟶ Sp o} (s' : Sp B ⟶ Sp o) (hs : spMap e ≫ s = s') (t : TObj g (N' ^ 2) J b s)
    (v : Ix g (N' ^ 2) → A) (hsh : t.Shape Mat κ) (hv : t.HasTh (𝟙 _) v) :
    ∃ t' : TObj g (N' ^ 2) J b s', t'.Shape Mat κ ∧ t'.HasTh (𝟙 _) (fun a => e (v a)) ∧
      ∀ w w' : J, t.Prim w w' → t'.Prim w w' := by sorry
