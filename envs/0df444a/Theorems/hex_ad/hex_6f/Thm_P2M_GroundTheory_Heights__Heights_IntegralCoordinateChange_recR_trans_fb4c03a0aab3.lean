-- Prove2me | Theorems.hex_ad.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_recR_trans_fb4c03a0aab3
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_recR_trans_fb4c03a0aab3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:42:20.171744+00:00
-- url     : https://prove2.me/theorems/ad6f1954-2d9b-5fab-9c16-83b0645fc057
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change rec R trans fb4c03a0aab3: P2 M Ground Theory Heights  Heights Integral Coordinate Change rec R trans fb4c03a0aab3
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change rec R trans fb4c03a0aab3 construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change rec R trans fb4c03a0aab3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L272-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L272-L296

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_recR_trans_fb4c03a0aab3 {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    (hG : IntCoordGeoNum.Statement) (hI : IntCoordArInt.Statement)
    (I : Ideal (MRing (dualBlocks T₂)) → (n : ℕ) → (Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T₂)) → ℝ)
    (Q : Ideal (MRing (dualBlocks T))) (n : ℕ) (M : Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T))
    (Ab : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T)) (s : MRing (dualBlocks T)) (hQ : Geo.IsArithVar Q (n + 1))
    (hM : ∀ j, Geo.IsSmoothHerm (M j)) (hAb : Geo.IsSmoothHerm Ab) (hs : Geo.IsSectionOn Q Ab s) :
    Geo.recR I (Q.comap (intCoordSubst A)) (fun j => intCoordLine B ⟨A, hBA⟩ (M j))
        (intCoordLine B ⟨A, hBA⟩ Ab) (intCoordSubst B s) =
      Geo.recR (transFam A B hBA I) Q M Ab s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«recR_trans» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_recR_trans_fb4c03a0aab3
