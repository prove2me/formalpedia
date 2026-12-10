-- Prove2me | Theorems.hex_90.hex_a9.Thm_GlobalTheory_ChowRigid_torsion_factor
-- name    : GlobalTheory.ChowRigid.torsion_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:05:44.328423+00:00
-- url     : https://prove2.me/theorems/90a9e01c-1320-5c16-886c-9d168188044f
-- title:
--   Chow Rigid: torsion factor
-- statement:
--   The Chow Rigid construction uses the torsion factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonHomOverAlgebraicClosure.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonHomOverAlgebraicClosure.lean#L26-L44

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointFactorIntegralSubalgebraStatement
import Definitions.hex_ae.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomOverAlgebraicClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ChowRigid
open GlobalTheory.Spread

theorem GlobalTheory.ChowRigid.torsion_factor (K : Type) [Field K] [CharZero K] (A : Over (Sp K)) [GrpObj A] (hA : IsAbelianScheme A)
    (n : ℕ) (hn : 0 < n) (B E : Type) [CommRing B] [CommRing E] [Algebra K B] [Algebra K E]
    (i : E →ₐ[K] B) (hι : Function.Injective i) (hint : ∀ b : B, IsIntegral K b → b ∈ i.range)
    (T : Over (Sp K)) (y : T ⟶ A) (hy : y ^ n = 1) (t : Sp B ⟶ T.left)
    (ht : t ≫ T.hom = spMap (algebraMap K B)) :
    ∃ x : Over.mk (spMap (algebraMap K E)) ⟶ A, x ^ n = 1 ∧ t ≫ y.left = spMap i.toRingHom ≫ x.left := by sorry
