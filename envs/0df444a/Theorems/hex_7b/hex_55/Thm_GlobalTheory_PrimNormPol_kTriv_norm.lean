-- Prove2me | Theorems.hex_7b.hex_55.Thm_GlobalTheory_PrimNormPol_kTriv_norm
-- name    : GlobalTheory.PrimNormPol.kTriv_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:22:35.18463+00:00
-- url     : https://prove2.me/theorems/7b552de0-b691-56fc-8e6a-8824aad848db
-- title:
--   Prim Norm Pol: k Triv norm
-- statement:
--   The Prim Norm Pol construction uses the k Triv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L135-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L135-L156

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : LB B.left}

theorem GlobalTheory.PrimNormPol.kTriv_norm (hL : L.IsLB) (hr : Out.Rigidified B L) (hK : Out.KTriv B L) (w : B ⟶ B)
    (hd : ∀ (T : Over S) (x y : T ⟶ B),
      diff₂ (fun q : T ⟶ B => normCls L w q.left) x y = diff₂ (ptCls L T) x y) :
    Out.KTriv B (cubeLB B ![𝟙 B, w] L) := by sorry
