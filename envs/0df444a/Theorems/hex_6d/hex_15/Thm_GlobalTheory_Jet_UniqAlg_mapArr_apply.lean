-- Prove2me | Theorems.hex_6d.hex_15.Thm_GlobalTheory_Jet_UniqAlg_mapArr_apply
-- name    : GlobalTheory.Jet.UniqAlg.mapArr_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:21:13.658664+00:00
-- url     : https://prove2.me/theorems/6d15afbc-d2f0-5e1b-a68e-fe49c3514adb
-- title:
--   Uniq Alg: map Arr apply
-- statement:
--   The Uniq Alg construction uses the map Arr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/JetUniquenessAlgebraic.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/JetUniquenessAlgebraic.lean#L146-L148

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
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}

theorem GlobalTheory.Jet.UniqAlg.mapArr_apply (ι : V →ₗ[ℂ] V') {j : ℕ} (F : Arr V n j) (α : Fin j → Fin n × Fin n) :
    mapArr ι n j F α = ι (F α) := by sorry
