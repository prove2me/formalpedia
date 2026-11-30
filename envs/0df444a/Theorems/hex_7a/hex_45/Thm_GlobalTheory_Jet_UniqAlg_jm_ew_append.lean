-- Prove2me | Theorems.hex_7a.hex_45.Thm_GlobalTheory_Jet_UniqAlg_jm_ew_append
-- name    : GlobalTheory.Jet.UniqAlg.jm_ew_append
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:43.241609+00:00
-- url     : https://prove2.me/theorems/7a453014-46ac-51e0-ae09-735c259b9cdc
-- title:
--   Uniq Alg: jm ew append
-- statement:
--   The Uniq Alg construction uses the jm ew append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/JetUniquenessAlgebraic.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/JetUniquenessAlgebraic.lean#L44-L48

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlicesStatement
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraic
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
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.UniqAlg
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem GlobalTheory.Jet.UniqAlg.jm_ew_append (E : Fin n → Fin n → Module.End ℂ V) (l1 l2 : List (Fin n × Fin n)) :
    ew E (l1 ++ l2) = ew E l1 * ew E l2 := by sorry
