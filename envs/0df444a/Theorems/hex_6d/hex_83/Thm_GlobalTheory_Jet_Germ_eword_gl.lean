-- Prove2me | Theorems.hex_6d.hex_83.Thm_GlobalTheory_Jet_Germ_eword_gl
-- name    : GlobalTheory.Jet.Germ.eword_gl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:11:36.418349+00:00
-- url     : https://prove2.me/theorems/6d83a66a-8fc0-56d3-a558-dba616e76169
-- title:
--   Germ: eword gl
-- statement:
--   The Germ construction uses the eword gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightGapBound.lean#L161-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightGapBound.lean#L161-L182

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Germ
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Jet.Germ.eword_gl {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : SmoothOnG ε f) (w w' : List (Fin n × Fin n))
    (a b c d : Fin n) :
    Eword ε (w ++ (a, b) :: (c, d) :: w') f 1 - Eword ε (w ++ (c, d) :: (a, b) :: w') f 1 =
      (if b = c then Eword ε (w ++ (a, d) :: w') f 1 else 0) -
        (if d = a then Eword ε (w ++ (c, b) :: w') f 1 else 0) := by sorry
