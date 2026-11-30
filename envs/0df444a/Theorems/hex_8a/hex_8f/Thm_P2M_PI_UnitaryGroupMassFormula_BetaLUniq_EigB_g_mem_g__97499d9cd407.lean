-- Prove2me | Theorems.hex_8a.hex_8f.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_g_mem_g__97499d9cd407
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_g_mem_g__97499d9cd407
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:55:20.850908+00:00
-- url     : https://prove2.me/theorems/8a8f1ca6-4488-5710-aa8b-f4c8d41ed263
-- title:
--   P2 M PI Unitary Group Mass Formula Beta LUniq Eig B g mem g  97499d9cd407: P2 M PI Unitary Group Mass Formula Beta LUniq Eig B g mem g  97499d9cd407
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta LUniq Eig B g mem g  97499d9cd407 construction uses the P2 M PI Unitary Group Mass Formula Beta LUniq Eig B g mem g  97499d9cd407 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L468-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L468-L469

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
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}

theorem P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_g_mem_g__97499d9cd407 (g : ℕ) {l : S.V} (hl : l ∈ Λ) : (g : 𝓞 E) • l ∈ Ideal.span {(g : 𝓞 E)} • Λ := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaLUniq».«EigB».«g_mem_gΛ» := P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_g_mem_g__97499d9cd407
