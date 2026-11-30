-- Prove2me | Theorems.hex_9c.hex_8f.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_herm___8161bf872ebb
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_herm___8161bf872ebb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:17:31.283964+00:00
-- url     : https://prove2.me/theorems/9c8f00de-c9f3-4ae4-9733-7b9d5652b91e
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X Iota herm   8161bf872ebb: P2 M PI Unitary Group Mass Formula Beta Mod X Iota herm   8161bf872ebb
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X Iota herm   8161bf872ebb construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X Iota herm   8161bf872ebb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L164-L165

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_herm___8161bf872ebb (x y : S.V) : S.hT y x = star (S.hT x y) := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«Iota».«herm''» := P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_herm___8161bf872ebb
