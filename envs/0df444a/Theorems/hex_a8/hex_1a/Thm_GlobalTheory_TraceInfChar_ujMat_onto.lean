-- Prove2me | Theorems.hex_a8.hex_1a.Thm_GlobalTheory_TraceInfChar_ujMat_onto
-- name    : GlobalTheory.TraceInfChar.ujMat_onto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:45:39.874787+00:00
-- url     : https://prove2.me/theorems/a81a692e-ab0e-5c3c-b18a-a1d98699aed1
-- title:
--   Trace Inf Char: uj Mat onto
-- statement:
--   The Trace Inf Char construction uses the uj Mat onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceInfinitesimal.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceInfinitesimal.lean#L21-L23

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Definitions.hex_1e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishesStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceInfinitesimal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep IsUnitEquiv)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TraceInfChar

theorem GlobalTheory.TraceInfChar.ujMat_onto {n : ℕ} {ε : Fin n → Bool} : ∀ x ∈ UJset ε, ∃ g, ujMat ε g = x := by sorry
