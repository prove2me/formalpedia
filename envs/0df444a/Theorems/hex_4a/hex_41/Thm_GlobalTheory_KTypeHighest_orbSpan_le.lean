-- Prove2me | Theorems.hex_4a.hex_41.Thm_GlobalTheory_KTypeHighest_orbSpan_le
-- name    : GlobalTheory.KTypeHighest.orbSpan_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:17.962738+00:00
-- url     : https://prove2.me/theorems/4a4108d9-2383-5eff-9884-f7c91c8b8e17
-- title:
--   KType Highest: orb Span le
-- statement:
--   The KType Highest construction uses the orb Span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MaxCompactIrreducibleHasHighestWeightAndIso.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MaxCompactIrreducibleHasHighestWeightAndIso.lean#L94-L96

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_53.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceHasWeightVectorStatement
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTorusWeightsFiniteDimensionalSubspaceStatement
import Definitions.hex_38.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactSpanHighestWeightLineStatement
import Definitions.hex_d8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKEquivariantGraphGoursatStatement
import Definitions.hex_3d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ}
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.KTypeHighest.orbSpan_le {S : Submodule ℂ H} (hKS : Formalism.MainNotions.S.IsKStableOn ε ρ S) {w : H} (hw : w ∈ S) :
    orbSpan ε ρ w ≤ S := by sorry
