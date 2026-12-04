-- Prove2me | Theorems.hex_68.hex_4c.Thm_MainStatements_Flath2_finiteDimensional_of_compact_bdd
-- name    : MainStatements.Flath2.finiteDimensional_of_compact_bdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:28:06.142804+00:00
-- url     : https://prove2.me/theorems/684cdd8d-67c8-55f8-ba6a-dd5bf0818a57
-- title:
--   Flath2: finite Dimensional of compact bdd
-- statement:
--   The Flath2 construction uses the finite Dimensional of compact bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/AdmissibleRepresentationFactorisation.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/AdmissibleRepresentationFactorisation.lean#L16-L39

import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
open MainStatements MainStatements.Flath2
open GlobalTheory.PRep (fixed smoothPart smoothRep IsSmooth)
open scoped Topology

theorem MainStatements.Flath2.finiteDimensional_of_compact_bdd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (X : Submodule ℂ E) {c : ℝ} (hc : 0 < c)
    (hX : ∀ x ∈ X, c * ‖x‖ ≤ ‖T x‖) : FiniteDimensional ℂ X := by sorry
