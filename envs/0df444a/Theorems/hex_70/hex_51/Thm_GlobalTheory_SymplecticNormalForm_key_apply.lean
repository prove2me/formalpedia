-- Prove2me | Theorems.hex_70.hex_51.Thm_GlobalTheory_SymplecticNormalForm_key_apply
-- name    : GlobalTheory.SymplecticNormalForm.key_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:19:09.982432+00:00
-- url     : https://prove2.me/theorems/705152c1-0e8c-5a34-a2a2-ed13ff4e107e
-- title:
--   Symplectic Normal Form: key apply
-- statement:
--   The Symplectic Normal Form construction uses the key apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRationalSymplecticBasisAdaptedCoisotropic.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRationalSymplecticBasisAdaptedCoisotropic.lean#L27-L31

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMatAddMul
import Definitions.hex_4f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatMemSpanOfRealMemSpanFinStatement
import Definitions.hex_52.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordsEqPairingsRationalSymplecticBasisStatement
import Definitions.hex_b2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLagrangianContainingIsotropicRatStatement
import Definitions.hex_ef.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatAlternatingOrthogonalOrthogonalLeStatement
import Definitions.hex_a9.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinearIndependentRatBasisAdaptedSubspaceStatement
import Definitions.hex_fc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDotProductMulVecEqOfLinearIndependentStatement
import Definitions.hex_db.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemPairingEqSingleNonradicalStatement
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsotropicDualOfSkewMatrixStatement
import Definitions.hex_20.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalSymplecticBasisAdaptedCoisotropic
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymplecticNormalForm

theorem GlobalTheory.SymplecticNormalForm.key_apply {a b r : ℕ} (A : Matrix (Fin a) (Fin r) ℚ) (Mq : Matrix (Fin r) (Fin r) ℚ)
    (B : Matrix (Fin b) (Fin r) ℚ) (i : Fin a) (j : Fin b) :
    (A * Mq * Bᵀ) i j = A i ⬝ᵥ Mq *ᵥ B j := by sorry
