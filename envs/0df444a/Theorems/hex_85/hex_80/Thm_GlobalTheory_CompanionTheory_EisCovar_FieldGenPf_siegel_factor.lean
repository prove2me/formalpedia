-- Prove2me | Theorems.hex_85.hex_80.Thm_GlobalTheory_CompanionTheory_EisCovar_FieldGenPf_siegel_factor
-- name    : GlobalTheory.CompanionTheory.EisCovar.FieldGenPf.siegel_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:17:27.417366+00:00
-- url     : https://prove2.me/theorems/85808005-70fd-5b50-abd5-a10d863ebf5f
-- title:
--   Field Gen Pf: siegel factor
-- statement:
--   The Field Gen Pf construction uses the siegel factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatImpliesFieldGeneration.lean#L27-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatImpliesFieldGeneration.lean#L27-L55

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_0d.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ComplementSubspace
import Definitions.hex_ab.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatImpliesFieldGeneration
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_0b.hex_f0.Thm_GlobalTheory_CompanionTheory_BruhatCell_blockMatrixTwoByTwoFin_injective
import Theorems.hex_3c.hex_49.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_blk4
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_cT
import Theorems.hex_fb.hex_02.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_eId
import Theorems.hex_3d.hex_0e.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_extB
import Theorems.hex_de.hex_33.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_inv
import Theorems.hex_32.hex_42.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_mul
import Theorems.hex_f4.hex_9d.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_neg
import Theorems.hex_02.hex_a1.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_one
import Theorems.hex_d3.hex_4f.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_zero
import Theorems.hex_a7.hex_9e.Thm_GlobalTheory_CompanionTheory_BruhatCell_eId_mul_eId
import Theorems.hex_be.hex_41.Thm_GlobalTheory_CompanionTheory_BruhatCell_exists_blockMatrixTwoByTwoFin_eq
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_CompanionTheory_BruhatCell_isUnit_det_cT
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_CompanionTheory_BruhatCell_is_siegel_parabolic_block_iff
import Theorems.hex_94.hex_e2.Thm_GlobalTheory_CompanionTheory_BruhatCell_unitary_mul
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_SmoothForms_Bracket_unitary_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar GlobalTheory.CompanionTheory.EisCovar.FieldGenPf
open GlobalTheory.CompanionTheory.BruhatCell (cT_mul cT_one cT_zero cT_neg cT_cT isUnit_det_cT cT_inv cT_blk4 cT_eId cT_extB
  eId_mul_eId exists_blockMatrixTwoByTwoFin_eq is_siegel_parabolic_block_iff unitary_mul blockMatrixTwoByTwoFin_injective)
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.EisCovar.FieldGenPf.siegel_factor (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) {n : ℕ}
    {p : Matrix (Fin (n + n)) (Fin (n + n)) K} (hp : IsUnitary σ (Jm K n) p) (hs : IsSiegelP p) :
    ∃ X A : Matrix (Fin n) (Fin n) K, cT σ X = X ∧ IsUnit A.det ∧ p = nB X * mA σ A := by sorry
