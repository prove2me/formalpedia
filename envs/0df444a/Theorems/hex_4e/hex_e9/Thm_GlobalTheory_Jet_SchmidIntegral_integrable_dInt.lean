-- Prove2me | Theorems.hex_4e.hex_e9.Thm_GlobalTheory_Jet_SchmidIntegral_integrable_dInt
-- name    : GlobalTheory.Jet.SchmidIntegral.integrable_dInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:18:28.468317+00:00
-- url     : https://prove2.me/theorems/4ee9663c-2020-5184-b039-2a2c1b4d0f7e
-- title:
--   Schmid Integral: integrable d Int
-- statement:
--   The Schmid Integral construction uses the integrable d Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightEventuallyZero.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightEventuallyZero.lean#L83-L88

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ff.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDerivPhiConj
import Definitions.hex_ca.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivExpEntry
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightEventuallyZero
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
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.SchmidIntegral
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.Jet.SchmidIntegral.integrable_dInt {ε : Fin n → Bool} {l : Fin n → Fin n → Mt → ℂ}
    (hl : ∀ c d, ContinuousOn (l c d) (Omega n)) (X : Mt) {z : Mt} (hz : z ∈ U1 ε) {w : KG ε → ℂ}
    (hw : Continuous w) : Integrable (fun k => dInt l X z k * w k) (muK ε) := by sorry
