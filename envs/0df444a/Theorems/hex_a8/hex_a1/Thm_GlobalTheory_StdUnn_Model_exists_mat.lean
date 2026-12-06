-- Prove2me | Theorems.hex_a8.hex_a1.Thm_GlobalTheory_StdUnn_Model_exists_mat
-- name    : GlobalTheory.StdUnn.Model.exists_mat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:43.13933+00:00
-- url     : https://prove2.me/theorems/a8a15ea2-906a-53a0-bcff-7ac9e06d9ea5
-- title:
--   Model: exists mat
-- statement:
--   The Model construction uses the exists mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/AdelicConjTransposeBlockMatrixTwoByTwoFin.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/AdelicConjTransposeBlockMatrixTwoByTwoFin.lean#L43-L47

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Theorems.hex_e6.hex_61.Thm_Formalism_HN_QuotientRealization_exists_mat
import Theorems.hex_87.hex_6d.Thm_GlobalTheory_SatakeWeyl_exists_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}

theorem GlobalTheory.StdUnn.Model.exists_mat (M N : Mx D (n + n) (n + n)) (h1 : M * N = 1) (h2 : N * M = 1)
    (h : adj M * blk4 0 1 (-1) 0 * M = blk4 0 1 (-1) 0) : ∃ g : G D n, mat g = M := by sorry
