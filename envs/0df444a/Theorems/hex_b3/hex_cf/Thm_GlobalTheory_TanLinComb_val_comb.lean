-- Prove2me | Theorems.hex_b3.hex_cf.Thm_GlobalTheory_TanLinComb_val_comb
-- name    : GlobalTheory.TanLinComb.val_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:06:06.276485+00:00
-- url     : https://prove2.me/theorems/b3cf51b2-89ed-5332-a264-01af5624920e
-- title:
--   Tan Lin Comb: val comb
-- statement:
--   The Tan Lin Comb construction uses the val comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L136-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L136-L160

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieBasisOfHolUnif
import Definitions.hex_31.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieComb
import Theorems.hex_21.hex_d9.Thm_GlobalTheory_Adelic_LinSys_val_comb
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.TanLinComb
variable {R : Type} [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ]
variable {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.TanLinComb.val_comb {x y : TP R (DualNumber ℂ) ⟶ G} (hx : IsT x) (hy : IsT y) (U : (TF (R := R) ℂ ⊗ G).left.Opens)
    (f : Γ((TF (R := R) ℂ ⊗ G).left, U)) (h0 : ⊤ ≤ x0 G ⁻¹ᵁ U) :
    ∃ t : TrivSqZeroExt ℂ (ℂ × ℂ), ∀ l : ℂ × ℂ →ₗ[ℂ] ℂ,
      valR (L ((mapP (Chart.scaleD (l ((1 : ℂ), (0 : ℂ)))) ≫ x) * (mapP (Chart.scaleD (l ((0 : ℂ), (1 : ℂ)))) ≫ y))).left U f =
        TrivSqZeroExt.map l t := by sorry
