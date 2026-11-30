-- Prove2me | Theorems.hex_cd.hex_07.Thm_PI_LocMassTypW_WGramP_hform_sum_right
-- name    : PI.LocMassTypW.WGramP.hform_sum_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:43:54.694958+00:00
-- url     : https://prove2.me/theorems/cd075ab3-a783-5f8f-b4ec-ce646337d7bc
-- title:
--   WGram P: hform sum right
-- statement:
--   The WGram P construction uses the hform sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L22-L31

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WGramP
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct

theorem PI.LocMassTypW.WGramP.hform_sum_right {A : Type} [CommRing A] {n m : ℕ} (σ : A →+* A)
    (J : Matrix (Fin n) (Fin n) A) (x : Fin n → A) (β : Fin m → A) (Y : Fin m → Fin n → A) :
    Formalism.UG.hform σ J x (∑ d, β d • Y d) = ∑ d, β d * Formalism.UG.hform σ J x (Y d) := by sorry
