-- Prove2me | Theorems.hex_9f.hex_d6.Thm_P2M_GlobalTheory_ParahoricConjBlocks_scal__2d501a600938
-- name    : P2M_GlobalTheory_ParahoricConjBlocks_scal__2d501a600938
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:01.206541+00:00
-- url     : https://prove2.me/theorems/9fd6857a-181a-5330-abc3-e54e89f05409
-- title:
--   P2 M Global Theory Parahoric Conj Blocks scal  2d501a600938: P2 M Global Theory Parahoric Conj Blocks scal  2d501a600938
-- statement:
--   The P2 M Global Theory Parahoric Conj Blocks scal  2d501a600938 construction uses the P2 M Global Theory Parahoric Conj Blocks scal  2d501a600938 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L15-L29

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

theorem P2M_GlobalTheory_ParahoricConjBlocks_scal__2d501a600938 {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (y : k) (n : ℤ) :
    (valuation k y ≤ 1 ∧ valuation k (y * (ϖ : k) ^ n) ≤ 1) ↔
      valuation k y ≤ valuation k ((ϖ : k) ^ max 0 (-n)) := by sorry

alias «GlobalTheory».«ParahoricConjBlocks».«scal₁» := P2M_GlobalTheory_ParahoricConjBlocks_scal__2d501a600938
