-- Prove2me | Theorems.hex_5d.hex_35.Thm_GlobalTheory_Jet_StdDer_isDer
-- name    : GlobalTheory.Jet.StdDer.isDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:42:32.878985+00:00
-- url     : https://prove2.me/theorems/5d35c0c7-2651-55a5-a177-7fb22e4ca864
-- title:
--   Std Der: is Der
-- statement:
--   The Std Der construction uses the is Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ActSingleNeZero.lean#L48-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ActSingleNeZero.lean#L48-L130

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.Jet.StdDer.isDer (n : ℕ) :
    IsDer (allPos n) stdRep ⊤ (fun a b => act (Matrix.single a b 1)) := by sorry
