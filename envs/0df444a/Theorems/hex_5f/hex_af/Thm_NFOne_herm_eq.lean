-- Prove2me | Theorems.hex_5f.hex_af.Thm_NFOne_herm_eq
-- name    : NFOne.herm_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T15:36:53.950789+00:00
-- url     : https://prove2.me/theorems/5faf0743-3ec2-4c2f-8c08-6534020e77cb
-- title:
--   NFOne: herm eq
-- statement:
--   The NFOne construction uses the herm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormFormOneUnitary/PRowWSColW.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormFormOneUnitary/PRowWSColW.lean#L50-L51

import Definitions.hex_d5.hex_6f.Def_Formalism_HermitianCurvature_OperatorsCommuteTranslations
import Definitions.hex_91.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormFormOneUnitary_PRowWSColW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.QuantumDeterminants
noncomputable section
open NFOne

theorem NFOne.herm_eq (k r : ℕ) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v w = ∑ i, star (w i) * (Hpk k r *ᵥ v) i := by sorry
