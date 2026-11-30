-- Prove2me | Theorems.hex_ce.hex_fb.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_sigma_on_KF
-- name    : PI.UnitaryGroupMassFormula.UnitDetRoot.sigma_on_KF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:45.953624+00:00
-- url     : https://prove2.me/theorems/cefbf4fa-674b-45e2-9f05-0b20eb96ad34
-- title:
--   Unit Det Root: sigma on KF
-- statement:
--   The Unit Det Root construction uses the sigma on KF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitDeterminantRoot/NormLeOneOfRoot.lean#L77-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitDeterminantRoot/NormLeOneOfRoot.lean#L77-L96

import Definitions.hex_20.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_GlobalLUnit
import Definitions.hex_74.hex_ac.Def_Lemmata_GeneralBFactLeftTer_Imports
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnitDetRoot
open PI

theorem PI.UnitaryGroupMassFormula.UnitDetRoot.sigma_on_KF {a : ℕ} {b c : ℤ} {d : ℕ} (hok : UnitDetRootDefs.CmOK a b c d) (σ : ℂ ≃+* ℂ) :
    (∀ x ∈ KF b d, σ x = x) ∨ (∀ x ∈ KF b d, σ x = conj x) := by sorry
