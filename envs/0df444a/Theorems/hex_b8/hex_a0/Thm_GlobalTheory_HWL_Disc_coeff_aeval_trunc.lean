-- Prove2me | Theorems.hex_b8.hex_a0.Thm_GlobalTheory_HWL_Disc_coeff_aeval_trunc
-- name    : GlobalTheory.HWL.Disc.coeff_aeval_trunc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:16:44.57304+00:00
-- url     : https://prove2.me/theorems/b8a0de07-a62d-5d0a-a0f9-9e93610feb66
-- title:
--   Disc: coeff aeval trunc
-- statement:
--   The Disc construction uses the coeff aeval trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L73-L77

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]

theorem GlobalTheory.HWL.Disc.coeff_aeval_trunc (y a : K⟦X⟧) (k m : ℕ) :
    coeff k (Polynomial.aeval y (trunc m a)) = ∑ i ∈ range m, coeff i a * coeff k (y ^ i) := by sorry
