-- Prove2me | Theorems.hex_65.hex_89.Thm_GlobalTheory_ShareOn_Definite_free_of_definite
-- name    : GlobalTheory.ShareOn.Definite.free_of_definite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:34:36.144151+00:00
-- url     : https://prove2.me/theorems/65899f3b-1b31-5955-bb30-4f717483f8af
-- title:
--   Definite: free of definite
-- statement:
--   The Definite construction uses the free of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCuspFormsFiniteRegularRepresentation.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCuspFormsFiniteRegularRepresentation.lean#L19-L28

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfFreePermuteStatement
import Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMulFinrankCharacterSpaceOfFreePermutedSummanStatement
import Definitions.hex_37.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedFrameCMUnitaryProofStatement
import Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnipotentUnitaryElementIsOneProofStatement
import Definitions.hex_b2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMatrixMajorantOperatorNormLeDefiniteStatement
import Definitions.hex_81.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUpperArithmeticGroupUnipotentUnitaryStatement
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTotallySplitRationalPrimeOfSplitsCompletelyStatement
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsDirectSumComponentsStatement
import Definitions.hex_b2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsDefiniteUnitaryFlagDomStatement
import Definitions.hex_7e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFiniteOfComponentsStatement
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCuspFormsFiniteRegularRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.Definite

theorem GlobalTheory.ShareOn.Definite.free_of_definite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.BalancedPointStatement E → GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.SmallElementStatement E → ∀ (r : ℕ) (U C : Type) [Group U] [MulAction U C] (M : TwoLevels E r U C), (M.p0 = 0 ∨ M.p0 = r) → LevelHyp M → ∀ (u : U) (c : C), u • c = c → u = 1 := by sorry
