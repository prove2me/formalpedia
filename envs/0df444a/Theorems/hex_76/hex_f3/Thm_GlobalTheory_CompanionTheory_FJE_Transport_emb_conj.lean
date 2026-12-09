-- Prove2me | Theorems.hex_76.hex_f3.Thm_GlobalTheory_CompanionTheory_FJE_Transport_emb_conj
-- name    : GlobalTheory.CompanionTheory.FJE.Transport.emb_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:08:53.783181+00:00
-- url     : https://prove2.me/theorems/76f37d42-5c22-52d8-9cb0-d50204fa48ea
-- title:
--   Transport: emb conj
-- statement:
--   The Transport construction uses the emb conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeTranslationPreserved.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeTranslationPreserved.lean#L143-L154

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_97.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeTranslationPreserved
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_78.hex_c0.Thm_GlobalTheory_CompanionTheory_BruhatCell_submatrix_fromBlocks_mul
import Theorems.hex_87.hex_45.Thm_GlobalTheory_CompanionTheory_EisCovar_submatrix_fromBlocks_mul
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_92.hex_c5.Thm_GlobalTheory_CompanionTheory_PcB_rational_map_block_matrix
import Theorems.hex_16.hex_03.Thm_GlobalTheory_CompanionTheory_ThTw_bl_add
import Theorems.hex_28.hex_61.Thm_GlobalTheory_CompanionTheory_ThTw_block_matrix_injective
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_CompanionTheory_ThTw_mat_nzx_sh
import Theorems.hex_b3.hex_05.Thm_GlobalTheory_FinWeil_WdCocycle_emb_conj
import Theorems.hex_07.hex_6d.Thm_GlobalTheory_NormSum_RatExtend_emb_conj
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_StdUnn_Frame_submatrix_fromBlocks_mul
import Theorems.hex_56.hex_51.Thm_GlobalTheory_StdUnn_Model_submatrix_fromBlocks_mul
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
import Theorems.hex_2a.hex_de.Thm_P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul__fc44919412b2
import Theorems.hex_f1.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_PcB_mat_mul__6cc775ba4caf
import Theorems.hex_d0.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_neg__ed70c0e3614a
import Theorems.hex_fc.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_one__3a6ae7513e6e
import Theorems.hex_04.hex_e9.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_zero__dde3632efe78
import Theorems.hex_44.hex_93.Thm_P2M_GlobalTheory_CompanionTheory_ThTw_block_mul__555796cb0573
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
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE GlobalTheory.CompanionTheory.FJE.Transport
open GlobalTheory.StdUnn.Model (submatrix_fromBlocks_mul)
open GlobalTheory.CompanionTheory.ThTw (block_mul₂ bl_add mat_nzx_sh block_matrix_injective adj_sub')
open GlobalTheory.CompanionTheory.PcB (mat_mul' rational_map_block_matrix rat_one' rat_zero' rat_neg')
open GlobalTheory.CompanionTheory.FourierN (mat_injective)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.FJE.Transport.emb_conj (M : Maps D hn) (g : G D p) {a b c d : Mx D p p} (hg : mat g = blk4 a b c d)
    (z' : hermA D ρ) (x y x' y' : Mx D ρ p)
    (h1 : y' ⬝ a + x' ⬝ c = y) (h2 : y' ⬝ b + x' ⬝ d = x)
    (h3 : adj x' = a ⬝ adj x - b ⬝ adj y) (h4 : adj y' = d ⬝ adj y - c ⬝ adj x)
    (h5 : z'.1 - x' ⬝ (d ⬝ adj y - c ⬝ adj x) = -(x ⬝ adj y)) :
    M.emb g * (M.nzx 0 x * M.sh y) = M.nzx z' x' * M.sh y' * M.emb g := by sorry
