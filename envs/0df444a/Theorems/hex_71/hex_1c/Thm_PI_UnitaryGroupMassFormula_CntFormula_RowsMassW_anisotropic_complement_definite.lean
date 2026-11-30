-- Prove2me | Theorems.hex_71.hex_1c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_anisotropic_complement_definite
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.anisotropic_complement_definite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:24.637159+00:00
-- url     : https://prove2.me/theorems/711c27a1-5cb0-549e-a90a-e29b67366cd5
-- title:
--   Rows Mass W: anisotropic complement definite
-- statement:
--   The Rows Mass W construction uses the anisotropic complement definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AnisotropicComplementDefinite.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AnisotropicComplementDefinite.lean#L199-L202

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_dc.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardLeOfNonpos
import Definitions.hex_eb.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AnisotropicComplementDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.anisotropic_complement_definite : WbDef := by sorry
