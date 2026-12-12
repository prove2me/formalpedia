-- Prove2me | Theorems.hex_a5.hex_f1.Thm_GlobalTheory_DenseAff_psi_snd
-- name    : GlobalTheory.DenseAff.psi_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:18.571677+00:00
-- url     : https://prove2.me/theorems/a5f14ce2-5208-5d9f-b880-58037dd10902
-- title:
--   Dense Aff: psi snd
-- statement:
--   The Dense Aff construction uses the psi snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseSectionsOfAlgebraicAffineNbhd.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseSectionsOfAlgebraicAffineNbhd.lean#L70-L74

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_47.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtChart
import Definitions.hex_40.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSectionsOfAlgebraicAffineNbhd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_cd.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_snd
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.DenseAff
variable (R A Ω : Type) [CommRing R] [CommRing A] [Algebra R A] [CommRing Ω] [Algebra R Ω]
    (U : Over (Sp R)) (j : Spec (CommRingCat.of A) ⟶ U.left)
    (hj : j ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)))

theorem GlobalTheory.DenseAff.psi_snd : psi R A Ω U j hj ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by sorry
