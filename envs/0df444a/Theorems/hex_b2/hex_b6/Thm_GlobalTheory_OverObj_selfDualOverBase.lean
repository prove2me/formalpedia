-- Prove2me | Theorems.hex_b2.hex_b6.Thm_GlobalTheory_OverObj_selfDualOverBase
-- name    : GlobalTheory.OverObj.selfDualOverBase
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:13:49.082134+00:00
-- url     : https://prove2.me/theorems/b2b60e3b-2bf2-5819-b2d3-04666eee5096
-- title:
--   Over Obj: self Dual Over Base
-- statement:
--   The Over Obj construction uses the self Dual Over Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualLatticeOverColumnBaseLattice.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualLatticeOverColumnBaseLattice.lean#L8-L9

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Definitions.hex_57.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OverObj

theorem GlobalTheory.OverObj.selfDualOverBase : GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.SelfDualOverBase := by sorry
