-- Prove2me | Theorems.hex_58.hex_f9.Thm_PI_VolStabS_RPA_kap_ae
-- name    : PI.VolStabS.RPA.kap_ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:59.128187+00:00
-- url     : https://prove2.me/theorems/58f94640-ff80-5b0c-8bac-95b2c91d92d7
-- title:
--   RPA: kap ae
-- statement:
--   The RPA construction uses the kap ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ESSymmApply.lean#L154-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ESSymmApply.lean#L154-L173

import Mathlib
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_08.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ESSymmApply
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
variable (m : ∀ i, Measure (W i)) (L : ∀ i, Set (W i))
variable {m L}
variable (m L)
variable [∀ i, SigmaFinite (m i)]
variable {m L}

theorem PI.VolStabS.RPA.kap_ae [Countable ι] (hLm : ∀ i, MeasurableSet (L i)) (S : Finset ι) :
    ∀ᵐ x ∂kap m L S, ∀ i, (i ∈ S → x i ∉ L i) ∧ (i ∉ S → x i ∈ L i) := by sorry
