-- Prove2me | Theorems.hex_b4.hex_b0.Thm_P2M_GlobalTheory_ParahoricConjBlocks_scal__25b0f72ec15d
-- name    : P2M_GlobalTheory_ParahoricConjBlocks_scal__25b0f72ec15d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:30:00.107528+00:00
-- url     : https://prove2.me/theorems/b4b0cba2-44ac-5177-a7c7-b6e84787d05c
-- title:
--   P2 M Global Theory Parahoric Conj Blocks scal  25b0f72ec15d: P2 M Global Theory Parahoric Conj Blocks scal  25b0f72ec15d
-- statement:
--   The P2 M Global Theory Parahoric Conj Blocks scal  25b0f72ec15d construction uses the P2 M Global Theory Parahoric Conj Blocks scal  25b0f72ec15d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L31-L47

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ParahoricConjBlocks_scal__25b0f72ec15d {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (y : k) (n : ℤ) :
    (valuation k y < 1 ∧ valuation k ((ϖ : k) ^ (-n) * y) < 1) ↔
      valuation k y ≤ valuation k ((ϖ : k) ^ (1 + max 0 n)) := by sorry

alias «GlobalTheory».«ParahoricConjBlocks».«scal₂» := P2M_GlobalTheory_ParahoricConjBlocks_scal__25b0f72ec15d
