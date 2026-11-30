-- Prove2me | Theorems.hex_76.hex_cd.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_iota_surjective_holds
-- name    : PI.UnitaryGroupMassFormula.BetaModX.Iota.iota_surjective_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:24.968188+00:00
-- url     : https://prove2.me/theorems/76cdad57-7c30-59c4-8cb6-9f541e615448
-- title:
--   Iota: iota surjective holds
-- statement:
--   The Iota construction uses the iota surjective holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L310-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L310-L315

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.BetaModX.Iota.iota_surjective_holds : IotaSurj := by sorry
