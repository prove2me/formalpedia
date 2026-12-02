-- Prove2me | Theorems.hex_94.hex_ed.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_pow__a711a0e4454e
-- name    : P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_pow__a711a0e4454e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:46.792698+00:00
-- url     : https://prove2.me/theorems/94ed5a0b-1ea1-5367-aeef-4302e24d5f8d
-- title:
--   P2 M Global Theory FGDepth Char Bound mv Is Int pow  a711a0e4454e: P2 M Global Theory FGDepth Char Bound mv Is Int pow  a711a0e4454e
-- statement:
--   The P2 M Global Theory FGDepth Char Bound mv Is Int pow  a711a0e4454e construction uses the P2 M Global Theory FGDepth Char Bound mv Is Int pow  a711a0e4454e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L54-L58

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]

theorem P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_pow__a711a0e4454e {v : AddValuation C (WithTop ℝ)} {σ : Type} {F : MvPowerSeries σ C}
    (hF : MvIsInt v F) (n : ℕ) : MvIsInt v (F ^ n) := by sorry

alias «GlobalTheory».«FGDepth».«CharBound».«mvIsInt_pow'» := P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_pow__a711a0e4454e
