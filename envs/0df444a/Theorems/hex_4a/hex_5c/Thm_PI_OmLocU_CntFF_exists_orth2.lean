-- Prove2me | Theorems.hex_4a.hex_5c.Thm_PI_OmLocU_CntFF_exists_orth2
-- name    : PI.OmLocU.CntFF.exists_orth2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:15:56.28069+00:00
-- url     : https://prove2.me/theorems/4a5cb402-2fd5-5097-b789-69bfcf289d02
-- title:
--   Cnt FF: exists orth2
-- statement:
--   The Cnt FF construction uses the exists orth2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/FFInert2Holds.lean#L37-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/FFInert2Holds.lean#L37-L74

import Mathlib
import Definitions.hex_08.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFIn
import Definitions.hex_f1.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFS
import Definitions.hex_a7.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_FFInert2Holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.CntFF
open Module PI.VolStabSW PI.VolStabSW.FFHS

theorem PI.OmLocU.CntFF.exists_orth2 {K : Type} [Field K] {σ : K →+* K} (h2 : ∃ z : K, z + σ z ≠ 0) :
    ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : V → V → K), IsHS σ h → finrank K V = m →
    ∃ f : Fin m → V, (∀ i j, i ≠ j → h (f i) (f j) = 0) ∧ ∀ i, h (f i) (f i) ≠ 0 := by sorry
