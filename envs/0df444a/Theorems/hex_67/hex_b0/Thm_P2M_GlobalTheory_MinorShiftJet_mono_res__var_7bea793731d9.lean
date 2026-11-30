-- Prove2me | Theorems.hex_67.hex_b0.Thm_P2M_GlobalTheory_MinorShiftJet_mono_res__var_7bea793731d9
-- name    : P2M_GlobalTheory_MinorShiftJet_mono_res__var_7bea793731d9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:20:18.069238+00:00
-- url     : https://prove2.me/theorems/67b0713b-227c-51fc-bbe9-f70ef9c85587
-- title:
--   P2 M Global Theory Minor Shift Jet mono res  var 7bea793731d9: P2 M Global Theory Minor Shift Jet mono res  var 7bea793731d9
-- statement:
--   The P2 M Global Theory Minor Shift Jet mono res  var 7bea793731d9 construction uses the P2 M Global Theory Minor Shift Jet mono res  var 7bea793731d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OddLevelBlockBoundAttained.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OddLevelBlockBoundAttained.lean#L71-L79

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SumEqOfIsHomogeneous
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockValueOnRowsEqStatement
import Definitions.hex_67.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataMainTermNormalFormAndLevelOneStatement
import Definitions.hex_d1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MainTermImpliesRowHypothesisStatement
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttained
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K] {V : VF K} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]

theorem P2M_GlobalTheory_MinorShiftJet_mono_res__var_7bea793731d9 {l i n0 n : ℕ} (hl : 5 ≤ l) (hn : n0 ≤ n) : S0 l i n0 ≤ S0 l i n := by sorry

alias «GlobalTheory».«MinorShiftJet».«mono_resι_var» := P2M_GlobalTheory_MinorShiftJet_mono_res__var_7bea793731d9
