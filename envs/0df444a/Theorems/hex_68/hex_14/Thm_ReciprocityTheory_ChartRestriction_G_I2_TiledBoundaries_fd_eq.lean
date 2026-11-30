-- Prove2me | Theorems.hex_68.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_I2_TiledBoundaries_fd_eq
-- name    : ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries.fd_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T15:03:47.076419+00:00
-- url     : https://prove2.me/theorems/6814cfd8-43a3-48cc-8df6-b4dfb20f0a3d
-- title:
--   Tiled Boundaries: fd eq
-- statement:
--   The Tiled Boundaries construction uses the fd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TiledBoundaries/MemSpanBn.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TiledBoundaries/MemSpanBn.lean#L27-L29

import Definitions.hex_f2.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_PointwiseNormSqPullbackTensorEqProd
import Definitions.hex_94.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_MemSpanBn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries
open ReciprocityTheory.ChartRestriction.G.I2 MeasureTheory Complex Module
noncomputable section
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries.fd_eq (X : PT E) (n : ℕ) : X.fd n = ZSpan.fundamentalDomain (Bn X n) := by sorry
