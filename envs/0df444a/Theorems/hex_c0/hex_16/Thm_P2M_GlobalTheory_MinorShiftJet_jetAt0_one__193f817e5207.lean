-- Prove2me | Theorems.hex_c0.hex_16.Thm_P2M_GlobalTheory_MinorShiftJet_jetAt0_one__193f817e5207
-- name    : P2M_GlobalTheory_MinorShiftJet_jetAt0_one__193f817e5207
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:18:45.739509+00:00
-- url     : https://prove2.me/theorems/c016943c-0c8e-47ef-89ba-860a912e967a
-- title:
--   P2 M Global Theory Minor Shift Jet jet At0 one  193f817e5207: P2 M Global Theory Minor Shift Jet jet At0 one  193f817e5207
-- statement:
--   The P2 M Global Theory Minor Shift Jet jet At0 one  193f817e5207 construction uses the P2 M Global Theory Minor Shift Jet jet At0 one  193f817e5207 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OddLevelBlockBoundAttained.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OddLevelBlockBoundAttained.lean#L67-L69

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

theorem P2M_GlobalTheory_MinorShiftJet_jetAt0_one__193f817e5207 {σ : Type} (G : MvPowerSeries σ K) : jetAt0 1 G = constantCoeff G := by sorry

alias «GlobalTheory».«MinorShiftJet».«jetAt0_one'» := P2M_GlobalTheory_MinorShiftJet_jetAt0_one__193f817e5207
