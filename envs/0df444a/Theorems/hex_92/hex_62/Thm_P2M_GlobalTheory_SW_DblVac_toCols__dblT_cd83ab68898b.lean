-- Prove2me | Theorems.hex_92.hex_62.Thm_P2M_GlobalTheory_SW_DblVac_toCols__dblT_cd83ab68898b
-- name    : P2M_GlobalTheory_SW_DblVac_toCols__dblT_cd83ab68898b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:22:16.464712+00:00
-- url     : https://prove2.me/theorems/9262d495-245d-5fd6-9378-c8864dc2e7b0
-- title:
--   P2 M Global Theory SW Dbl Vac to Cols  dbl T cd83ab68898b: P2 M Global Theory SW Dbl Vac to Cols  dbl T cd83ab68898b
-- statement:
--   The P2 M Global Theory SW Dbl Vac to Cols  dbl T cd83ab68898b construction uses the P2 M Global Theory SW Dbl Vac to Cols  dbl T cd83ab68898b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledVacuumEqHermitianCharacter.lean#L297-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledVacuumEqHermitianCharacter.lean#L297-L301

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_f8.hex_98.Thm_P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblVac
open DiagSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} {X : Data E r}

theorem P2M_GlobalTheory_SW_DblVac_toCols__dblT_cd83ab68898b (y₁ y₂ : Matrix (Fin n) (Fin r) E) :
    (Matrix.fromCols y₁ y₂ * dblT X).toCols₁ = y₁ - y₂ := by sorry

alias «GlobalTheory».«SW».«DblVac».«toCols₁_dblT» := P2M_GlobalTheory_SW_DblVac_toCols__dblT_cd83ab68898b
