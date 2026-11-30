-- Prove2me | Theorems.hex_da.hex_2a.Thm_GlobalTheory_ParahoricConjBlocks_mem_KO_val_iff
-- name    : GlobalTheory.ParahoricConjBlocks.mem_KO_val_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:37.0935+00:00
-- url     : https://prove2.me/theorems/da2a38ff-227d-4b41-9701-7e7de1511830
-- title:
--   Parahoric Conj Blocks: mem KO val iff
-- statement:
--   The Parahoric Conj Blocks construction uses the mem KO val iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L59-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L59-L74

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

theorem GlobalTheory.ParahoricConjBlocks.mem_KO_val_iff {n : Type} [Fintype n] [DecidableEq n] (y : Matrix n n k) :
    y ∈ Units.val '' (KO k n : Set (GL n k)) ↔ (∀ i j, valuation k (y i j) ≤ 1) ∧ valuation k y.det = 1 := by sorry
