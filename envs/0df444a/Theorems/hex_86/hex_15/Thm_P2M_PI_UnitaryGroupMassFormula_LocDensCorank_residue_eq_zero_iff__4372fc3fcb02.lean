-- Prove2me | Theorems.hex_86.hex_15.Thm_P2M_PI_UnitaryGroupMassFormula_LocDensCorank_residue_eq_zero_iff__4372fc3fcb02
-- name    : P2M_PI_UnitaryGroupMassFormula_LocDensCorank_residue_eq_zero_iff__4372fc3fcb02
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:38:12.37796+00:00
-- url     : https://prove2.me/theorems/8615a6c0-6b08-5295-9331-c440d5fe0140
-- title:
--   P2 M PI Unitary Group Mass Formula Loc Dens Corank residue eq zero iff  4372fc3fcb02: P2 M PI Unitary Group Mass Formula Loc Dens Corank residue eq zero iff  4372fc3fcb02
-- statement:
--   The P2 M PI Unitary Group Mass Formula Loc Dens Corank residue eq zero iff  4372fc3fcb02 construction uses the P2 M PI Unitary Group Mass Formula Loc Dens Corank residue eq zero iff  4372fc3fcb02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/ResidueEqZeroIff.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/ResidueEqZeroIff.lean#L137-L140

import Mathlib
import Definitions.hex_52.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSTop
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_9c.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_ResidueEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open NumberField Formalism.MainNotions.S PI.UnitaryGroupMassFormula.CntFormula
open Classical ValuativeRel

theorem P2M_PI_UnitaryGroupMassFormula_LocDensCorank_residue_eq_zero_iff__4372fc3fcb02 (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsDiscreteValuationRing 𝒪[F]] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (x : 𝒪[F]) :
    IsLocalRing.residue 𝒪[F] x = 0 ↔ ϖ ∣ x := by sorry

alias «PI».«UnitaryGroupMassFormula».«LocDensCorank».«residue_eq_zero_iff'» := P2M_PI_UnitaryGroupMassFormula_LocDensCorank_residue_eq_zero_iff__4372fc3fcb02
