-- Prove2me | Theorems.hex_b9.hex_3a.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_GluedLatticeMass_nondeg
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.nondeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:07:09.370682+00:00
-- url     : https://prove2.me/theorems/b93a39b5-9a62-5f35-a945-727ebd87f6bb
-- title:
--   Glued Lattice Mass: nondeg
-- statement:
--   The Glued Lattice Mass construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanRankOneLine.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanRankOneLine.lean#L36-L68

import Mathlib
import Definitions.hex_a6.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IsomFixIff
import Definitions.hex_f5.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanRankOneLine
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
open Formalism.HermitianLattices.Ext.L3 GluedLatticeMass OrbitSumPf
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.nondeg {h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K} {z : V1} {t : ℕ} (hH : GlueHyp K F h1 z t) :
    Formalism.L2.SG.Pf.Cnt.Nondeg h1 := by sorry
