-- Prove2me | Theorems.hex_b4.hex_d6.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_le_localization_of_le_localization__94eae54c80ed
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_le_localization_of_le_localization__94eae54c80ed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:10.373352+00:00
-- url     : https://prove2.me/theorems/b4d6fd3c-4be3-47c0-990a-e8589ed15f4d
-- title:
--   P2 M PI Unitary Group Mass Formula Beta LUniq Eig B localization le localization of le localization  94eae54c80ed: P2 M PI Unitary Group Mass Formula Beta LUniq Eig B localization le localization of l
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta LUniq Eig B localization le localization of le localization  94eae54c80ed construction uses the P2 M PI Unitary Group Mass Formula Beta LUniq Eig B localization le localization of le localization  94eae54c80ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L62-L70

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module (𝓞 E) W]

theorem P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_le_localization_of_le_localization__94eae54c80ed (p : Ideal (𝓞 E)) [hp : p.IsPrime] {M N : Submodule (𝓞 E) W}
    (h : N ≤ Formalism.HermitianLatticesTheory.localization₂ p M) : Formalism.HermitianLatticesTheory.localization₂ p N ≤ Formalism.HermitianLatticesTheory.localization₂ p M := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaLUniq».«EigB».«localization_le_localization_of_le_localization'» := P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_le_localization_of_le_localization__94eae54c80ed
