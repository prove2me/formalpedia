-- Prove2me | Theorems.hex_61.hex_a2.Thm_Formalism_L2_SG_LoopsCut_xi_nonneg
-- name    : Formalism.L2.SG.LoopsCut.xi_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:21:51.810393+00:00
-- url     : https://prove2.me/theorems/61a27893-f7cc-528c-88e4-b18527da25ca
-- title:
--   Loops Cut: xi nonneg
-- statement:
--   The Loops Cut construction uses the xi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean#L183-L188

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.LoopsCut.xi_nonneg {C : ℝ} {k m f : ℕ} {b v NT : ℝ} {Xi : ℕ → ℝ} (h : Formalism.HermitianLatticeCounting.LatticeSumBounds.XiHyp C k m f b v NT Xi)
    (s : ℕ) (h2 : 2 ≤ s) (hk : s ≤ k) : 0 ≤ Xi s := by sorry
