-- Prove2me | Theorems.hex_97.hex_e1.Thm_GlobalTheory_CurvInterp_HodgeConj_block_map_conj
-- name    : GlobalTheory.CurvInterp.HodgeConj.block_map_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:56:02.57151+00:00
-- url     : https://prove2.me/theorems/97e14f42-7b80-563d-b27c-785c4cd2d053
-- title:
--   Hodge Conj: block map conj
-- statement:
--   The Hodge Conj construction uses the block map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L49-L56

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeSmoothConj
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_70.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGood
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open Matrix Filter Topology Asymptotics
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.HodgeConj

theorem GlobalTheory.CurvInterp.HodgeConj.block_map_conj {a b g : ℕ} (Q : Matrix (Fin a) (Fin g) ℂ) (Q' : Matrix (Fin b) (Fin g) ℂ)
    (Y : Matrix (Fin g) (Fin g) ℝ) :
    (Q * (Y.map Complex.ofReal)⁻¹ * Q'ᴴ).map (starRingEnd ℂ) =
      Q.map (starRingEnd ℂ) * (Y.map Complex.ofReal)⁻¹ * (Q'.map (starRingEnd ℂ))ᴴ := by sorry
