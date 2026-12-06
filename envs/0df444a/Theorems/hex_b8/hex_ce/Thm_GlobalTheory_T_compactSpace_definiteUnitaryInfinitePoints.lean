-- Prove2me | Theorems.hex_b8.hex_ce.Thm_GlobalTheory_T_compactSpace_definiteUnitaryInfinitePoints
-- name    : GlobalTheory.T.compactSpace_definiteUnitaryInfinitePoints
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:04:59.135508+00:00
-- url     : https://prove2.me/theorems/b8ceeb81-f31b-5a93-b410-a614fe811a70
-- title:
--   T: compact Space definite Unitary Infinite Points
-- statement:
--   The T construction uses the compact Space definite Unitary Infinite Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CompactSpaceDefiniteUnitaryInfinitePointsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CompactSpaceDefiniteUnitaryInfinitePointsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CompactSpaceDefiniteUnitaryInfinitePoints
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_e7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CompactSpaceDefiniteUnitaryInfinitePointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compactSpace_definiteUnitaryInfinitePoints : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), CompactSpace (infU E n) := by sorry
