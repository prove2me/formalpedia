-- Prove2me | Theorems.hex_92.hex_ab.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_GluedLatticeMass_isomFix_iff
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.isomFix_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:35:25.498768+00:00
-- url     : https://prove2.me/theorems/92ab4052-197f-50ec-b1aa-674e9be16f96
-- title:
--   Glued Lattice Mass: isom Fix iff
-- statement:
--   The Glued Lattice Mass construction uses the isom Fix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/IsomFixIff.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/IsomFixIff.lean#L71-L79

import Mathlib
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
import Definitions.hex_ac.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOf
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
import Definitions.hex_a6.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IsomFixIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [Module (𝓞 K) V1] [IsScalarTower (𝓞 K) K V1]

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.isomFix_iff (h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K) (z : V1) (g : V1 ≃ₗ[K] V1) :
    g ∈ Formalism.L2.SG.Pf.Cnt.isomFix h1 (Submodule.span K {z}) ↔ g ∈ hz h1 z := by sorry
