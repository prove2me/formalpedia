-- Prove2me | Theorems.hex_a3.hex_a7.Thm_GlobalTheory_ShFam_Hor_LogCh_PerGrowth_differentiableOn_matrix_inv_apply_of_entries
-- name    : GlobalTheory.ShFam.Hor.LogCh.PerGrowth.differentiableOn_matrix_inv_apply_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:00:04.257359+00:00
-- url     : https://prove2.me/theorems/a3a7c13e-fa7d-5094-915e-c740f9dbfeca
-- title:
--   Per Growth: differentiable On matrix inv apply of entries
-- statement:
--   The Per Growth construction uses the differentiable On matrix inv apply of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodsPolyGrowthOfBoundedCoisotropic.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodsPolyGrowthOfBoundedCoisotropic.lean#L39-L48

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLagrangianDualPairInCoisotropicStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMulStatement
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicDualFamilyLinearIndependentRankEqTwoMulStatement
import Definitions.hex_47.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfRealIndependentIsotropicHermitianStatement
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsPeriodMatrixHermitianStatement
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixPolynomialGrowthPuncturedPolydiscStatement
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImRealCombinationEqDotProductStatement
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRealCombinationsOfIndependentStatement
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthOfSpanningCombinationsStatement
import Definitions.hex_d1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthMatrixMulBoundedVectorsStatement
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodsPolyGrowthOfBoundedCoisotropic
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.PerGrowth

theorem GlobalTheory.ShFam.Hor.LogCh.PerGrowth.differentiableOn_matrix_inv_apply_of_entries {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Set V} {d : ℕ}
    {A : V → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun b => A b i j) B)
    (hd : ∀ b ∈ B, (A b).det ≠ 0) (i j : Fin d) :
    DifferentiableOn ℂ (fun b => (A b)⁻¹ i j) B := by sorry
