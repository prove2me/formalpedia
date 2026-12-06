-- Prove2me | Theorems.hex_cd.hex_83.Thm_UpperTheory_V_Af_Fin_ctFin
-- name    : UpperTheory.V.Af.Fin.ctFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:38:40.366578+00:00
-- url     : https://prove2.me/theorems/cd83dada-c0b1-51df-8849-67609be1f328
-- title:
--   Fin: ct Fin
-- statement:
--   The Fin construction uses the ct Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/FormsFinite.lean#L38-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/FormsFinite.lean#L38-L70

import Definitions.hex_5c.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIdempotentDecompositionMixedSpace
import Definitions.hex_1c.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsAutomorphicFormOfBddSubmodule
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAutomorphicSaturationSubmodule
import Definitions.hex_42.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalOfBddCuspidal
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_ce.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsConstantTermLinearMapEquivariantUniversalE
import Definitions.hex_c7.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermSpaceTypesOfBdd
import Definitions.hex_5e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermSpaceCentreOfBdd
import Definitions.hex_c6.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermSpaceAutomorphicProperties
import Definitions.hex_1e.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgebraicModuleOfVanishingBlock
import Definitions.hex_d5.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SiegelLeviBlockAevalStable
import Definitions.hex_d4.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SlSpPreservesGrowthAndLevel
import Definitions.hex_ec.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSlSpReduction
import Definitions.hex_98.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalOfFiniteDimensionalLeviSlices
import Definitions.hex_21.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
variable {K : Type} [Field K] [NumberField K]

theorem UpperTheory.V.Af.Fin.ctFin {r s : ℕ} (h₁ : FinAt K r) (h₂ : FinAt K s) {S : Submodule ℂ (archSmooth K (r + s))} (hS : Bdd S)
    (hK : Sat S) : FiniteDimensional ℂ (ctSp r S) := by sorry
