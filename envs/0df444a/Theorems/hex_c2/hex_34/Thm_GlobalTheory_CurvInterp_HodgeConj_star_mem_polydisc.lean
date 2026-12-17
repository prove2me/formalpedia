-- Prove2me | Theorems.hex_c2.hex_34.Thm_GlobalTheory_CurvInterp_HodgeConj_star_mem_polydisc
-- name    : GlobalTheory.CurvInterp.HodgeConj.star_mem_polydisc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:52:00.848524+00:00
-- url     : https://prove2.me/theorems/c2347406-652c-5d43-9641-70cbe37cc54b
-- title:
--   Hodge Conj: star mem polydisc
-- statement:
--   The Hodge Conj construction uses the star mem polydisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L39-L41

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeSmoothConj
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_70.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGood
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

theorem GlobalTheory.CurvInterp.HodgeConj.star_mem_polydisc {n : ℕ} {ρ : ℝ} {z : Fin n → ℂ} (hz : z ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.polydisc n ρ) :
    star z ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.polydisc n ρ := by sorry
