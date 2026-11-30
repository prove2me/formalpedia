-- Prove2me | Theorems.hex_cd.hex_37.Thm_UpperTheory_Esk_CountingMeasureInvariance_pres_prod
-- name    : UpperTheory.Esk.CountingMeasureInvariance.pres_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:40.899815+00:00
-- url     : https://prove2.me/theorems/cd3755e7-a726-4d12-96e9-6329b9577754
-- title:
--   Counting Measure Invariance: pres prod
-- statement:
--   The Counting Measure Invariance construction uses the pres prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CountingMeasureInvarianceProof.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CountingMeasureInvarianceProof.lean#L31-L33

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_9d.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CountingMeasureInvarianceProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CountingMeasureInvariance
variable {G Ω X : Type} [Group G] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable Ω]
  [MeasurableSpace X] [MulAction G Ω] [MulAction G X]

theorem UpperTheory.Esk.CountingMeasureInvariance.pres_prod (μ : Measure X) [SigmaFinite μ] (hμ : Pres G μ) :
    Pres G ((Measure.count : Measure Ω).prod μ) := by sorry
