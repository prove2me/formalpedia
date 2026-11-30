-- Prove2me | Theorems.hex_5a.hex_5f.Thm_GlobalTheory_T_isOpen_isCompact_twoBlockParahoricSubgroup
-- name    : GlobalTheory.T.isOpen_isCompact_twoBlockParahoricSubgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:13.277212+00:00
-- url     : https://prove2.me/theorems/5a5f6e69-b566-480f-b7d0-a7a1254b3c01
-- title:
--   T: is Open is Compact two Block Parahoric Subgroup
-- statement:
--   The T construction uses the is Open is Compact two Block Parahoric Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenIsCompactTwoBlockParahoricSubgroupStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenIsCompactTwoBlockParahoricSubgroupStatement.lean#L6-L9

import Mathlib
import Definitions.hex_f4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenIsCompactTwoBlockParahoricSubgroup
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenIsCompactTwoBlockParahoricSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isOpen_isCompact_twoBlockParahoricSubgroup : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D],
    IsOpen (parahoric k A D : Set (GL (A ⊕ D) k)) ∧ IsCompact (parahoric k A D : Set (GL (A ⊕ D) k)) := by sorry
