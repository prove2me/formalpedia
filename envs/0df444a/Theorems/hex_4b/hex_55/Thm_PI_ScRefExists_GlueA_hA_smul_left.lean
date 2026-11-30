-- Prove2me | Theorems.hex_4b.hex_55.Thm_PI_ScRefExists_GlueA_hA_smul_left
-- name    : PI.ScRefExists.GlueA.hA_smul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:56:16.098045+00:00
-- url     : https://prove2.me/theorems/4b55015a-0f56-4f82-8eee-724e348e1a0d
-- title:
--   Glue A: h A smul left
-- statement:
--   The Glue A construction uses the h A smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeReferenceFrame/HANegRight.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeReferenceFrame/HANegRight.lean#L82-L86

import Mathlib
import Definitions.hex_08.hex_b7.Def_Formalism_PeriodIntegrals_ScRefExists
import Definitions.hex_cb.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HANegRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.GlueA
variable (I : Formalism.MainNotions.S.AutInst)

theorem PI.ScRefExists.GlueA.hA_smul_left (c : (I.E ⊗[I.F] Af I.F)) (x y : VA I) : hA I (c • x) y = sigA I c * hA I x y := by sorry
