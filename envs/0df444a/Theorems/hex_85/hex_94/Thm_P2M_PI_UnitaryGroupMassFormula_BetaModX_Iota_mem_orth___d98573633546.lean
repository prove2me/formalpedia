-- Prove2me | Theorems.hex_85.hex_94.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_orth___d98573633546
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_orth___d98573633546
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:01:07.380072+00:00
-- url     : https://prove2.me/theorems/859437eb-b3e2-4868-bd1a-20b61e600814
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X Iota mem orth   d98573633546: P2 M PI Unitary Group Mass Formula Beta Mod X Iota mem orth   d98573633546
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X Iota mem orth   d98573633546 construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X Iota mem orth   d98573633546 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L167-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L167-L168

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

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_orth___d98573633546 {U : Submodule E S.V} {v : S.V} : v ∈ orth S U ↔ ∀ x ∈ U, S.hT x v = 0 := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«Iota».«mem_orth''» := P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_orth___d98573633546
