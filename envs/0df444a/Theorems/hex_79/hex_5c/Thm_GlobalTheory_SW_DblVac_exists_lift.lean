-- Prove2me | Theorems.hex_79.hex_5c.Thm_GlobalTheory_SW_DblVac_exists_lift
-- name    : GlobalTheory.SW.DblVac.exists_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:21:53.741198+00:00
-- url     : https://prove2.me/theorems/795c201f-2598-5f5e-be6d-05b04dd622a1
-- title:
--   Dbl Vac: exists lift
-- statement:
--   The Dbl Vac construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledVacuumEqHermitianCharacter.lean#L314-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledVacuumEqHermitianCharacter.lean#L314-L355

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
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_SW_HAct_skew
import Theorems.hex_15.hex_2c.Thm_GlobalTheory_SW_Vac_exists_lift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.SW.DblVac.exists_lift {L₁ L₂ : Lt E r} {β : Matrix (Fin r) (Fin r) E}
    (hβ : ∀ d ∈ L₁ ⊔ L₂, ∃ y₁ ∈ L₁, ∃ y₂ ∈ L₂, Sum.elim y₁ y₂ ᵥ* dblT X = Sum.elim d (d ᵥ* β))
    (Λ : Lt E n) {d : Matrix (Fin n) (Fin r) E} (hd : d ∈ tens Λ (L₁ ⊔ L₂)) :
    ∃ y₁ ∈ tens Λ L₁, ∃ y₂ ∈ tens Λ L₂, y₁ - y₂ = d ∧
      (1 / 2 : E) • ((y₁ + y₂) * skew X) = d * β := by sorry
