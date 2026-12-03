-- Prove2me | Theorems.hex_b4.hex_9d.Thm_PI_UnitaryGroupMassFormula_AlgWtDualEx_match_inv
-- name    : PI.UnitaryGroupMassFormula.AlgWtDualEx.match_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:56.98363+00:00
-- url     : https://prove2.me/theorems/b49dc8ab-6708-47c8-804f-a597de28e4d2
-- title:
--   Alg Wt Dual Ex: match inv
-- statement:
--   The Alg Wt Dual Ex construction uses the match inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/AlgDualCore.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/AlgDualCore.lean#L18-L28

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
variable {L n}

theorem PI.UnitaryGroupMassFormula.AlgWtDualEx.match_inv (γ : GQ L n) (γ₀ : GL (Fin n) L) (h : Match L n γ γ₀) : Match L n γ⁻¹ γ₀⁻¹ := by sorry
