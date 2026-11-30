-- Prove2me | Theorems.hex_78.hex_57.Thm_PI_VolStabS_RPA_Qm_integral
-- name    : PI.VolStabS.RPA.Qm_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:56.565422+00:00
-- url     : https://prove2.me/theorems/78574be2-7938-5e51-8720-0e2ce622590c
-- title:
--   RPA: Qm integral
-- statement:
--   The RPA construction uses the Qm integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/KapIntegral.lean#L16-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/KapIntegral.lean#L16-L92

import Mathlib
import Definitions.hex_08.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ESSymmApply
import Definitions.hex_18.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_KapIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable {m : ∀ i, Measure (W i)} {L : ∀ i, Set (W i)} [∀ i, SigmaFinite (m i)]

theorem PI.VolStabS.RPA.Qm_integral [DecidableEq ι] (hfin : ∀ i, m i (L i) ≠ ⊤) (hT : TailH m L)
    {S T : Finset ι} (hST : S ⊆ T) (g : ∀ i, W i → ℂ) (hg : ∀ i, Integrable (g i) (m i)) :
    Integrable (fun z => ∏ j ∈ T.subtype (fun i => i ∉ S), g j.1 (z j)) (Qm m L S) ∧
    ∫ z, ∏ j ∈ T.subtype (fun i => i ∉ S), g j.1 (z j) ∂Qm m L S =
      (∏ i ∈ T \ S, ∫ w, g i w ∂(mu m L S i)) * (tl m L T : ℂ) := by sorry
