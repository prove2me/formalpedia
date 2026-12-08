-- Prove2me | Theorems.hex_7b.hex_1d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_GluedLatticeMass_jordan_rank_one_line
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.jordan_rank_one_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:07:39.318244+00:00
-- url     : https://prove2.me/theorems/7b1ddae8-4c76-5518-99d6-3852d9c8cbb1
-- title:
--   Glued Lattice Mass: jordan rank one line
-- statement:
--   The Glued Lattice Mass construction uses the jordan rank one line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanRankOneLine.lean#L84-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanRankOneLine.lean#L84-L106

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.jordan_rank_one_line {h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K} {z : V1} {t : ℕ} (hzz : h1 z z = -((t : ℕ) : K))
    (ht : 0 < t) (hz : z ≠ 0) (𝔭 : Ideal (𝓞 F)) :
    Formalism.L2.SG.Pf.Cnt.IsJordanIn h1 (Submodule.span K {z}) (Submodule.span (𝓞 K) {z}) 𝔭
      (fun _ => z) (fun _ => -((t : ℕ) : 𝓞 F)) := by sorry
