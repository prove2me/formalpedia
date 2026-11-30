-- Prove2me | Theorems.hex_55.hex_0c.Thm_PI_GreenHCLabel_basics_lin_zero
-- name    : PI.GreenHCLabel.basics_lin_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:30:31.641035+00:00
-- url     : https://prove2.me/theorems/550c9d72-1983-487d-a901-8b6c2678c787
-- title:
--   Green HCLabel: basics lin zero
-- statement:
--   The Green HCLabel construction uses the basics lin zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HarishChandraLabels/Basics.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HarishChandraLabels/Basics.lean#L28-L28

import Mathlib
import Definitions.hex_40.hex_69.Def_Formalism_PadicSubsetSums_CentralIdempotents_IsConstituent
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_57.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HarishChandraLabels_SupportExistsOf
import Definitions.hex_ee.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HarishChandraLabels_Basics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES CategoryTheory Polynomial
noncomputable section
open PI PI.GreenHCLabel
variable {Γ : Type} [Group Γ]

theorem PI.GreenHCLabel.basics_lin_zero (σ τ : FDRep ℂ Γ) : basicsLin (0 : σ ⟶ τ) = 0 := by sorry
