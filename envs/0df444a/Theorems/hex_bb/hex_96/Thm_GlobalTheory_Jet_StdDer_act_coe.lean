-- Prove2me | Theorems.hex_bb.hex_96.Thm_GlobalTheory_Jet_StdDer_act_coe
-- name    : GlobalTheory.Jet.StdDer.act_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:18:48.322423+00:00
-- url     : https://prove2.me/theorems/bb96a5b0-20bf-4c31-8384-5e9cb8ea65c4
-- title:
--   Std Der: act coe
-- statement:
--   The Std Der construction uses the act coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ActSingleNeZero.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ActSingleNeZero.lean#L43-L44

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Jet
open GlobalTheory.Jet.StdDer

theorem GlobalTheory.Jet.StdDer.act_coe {n : ℕ} (y : Matrix (Fin n) (Fin n) ℂ) (v : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n)))) :
    (act y v : EuclideanSpace ℂ (Fin n)) = stdRep y v := by sorry
