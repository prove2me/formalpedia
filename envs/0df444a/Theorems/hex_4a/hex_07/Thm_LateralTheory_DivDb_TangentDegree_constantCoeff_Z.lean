-- Prove2me | Theorems.hex_4a.hex_07.Thm_LateralTheory_DivDb_TangentDegree_constantCoeff_Z
-- name    : LateralTheory.DivDb.TangentDegree.constantCoeff_Z
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:49.69427+00:00
-- url     : https://prove2.me/theorems/4a07ec8f-6549-57e9-97df-71959859a8e5
-- title:
--   Tangent Degree: constant Coeff Z
-- statement:
--   The Tangent Degree construction uses the constant Coeff Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean#L29-L31

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]

theorem LateralTheory.DivDb.TangentDegree.constantCoeff_Z {N : ℕ} (Y : Mat C N) (i j : Fin N) : PowerSeries.constantCoeff (Z Y i j) = Y i j := by sorry
