-- Prove2me | Theorems.hex_d4.hex_26.Thm_PI_IwaMeasEx_Wau_Cpt_isCompact_Bx
-- name    : PI.IwaMeasEx.Wau.Cpt.isCompact_Bx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:56:52.64316+00:00
-- url     : https://prove2.me/theorems/d4264521-31d0-5b78-a024-0e3a336a88c2
-- title:
--   Cpt: is Compact Bx
-- statement:
--   The Cpt construction uses the is Compact Bx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NatSmulMulEq.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NatSmulMulEq.lean#L20-L21

import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
open PI.IwaMeasEx.Wau.Cpt
variable (I : AutInst)

theorem PI.IwaMeasEx.Wau.Cpt.isCompact_Bx (N : ℕ) : IsCompact (Bx I N) := by sorry
