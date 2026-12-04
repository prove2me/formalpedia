-- Prove2me | Theorems.hex_6a.hex_95.Thm_Formalism_L2_SG_LoopsCut_log_size
-- name    : Formalism.L2.SG.LoopsCut.log_size
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:47:04.970976+00:00
-- url     : https://prove2.me/theorems/6a956ba9-49ed-5ac5-8126-edee47f37bfa
-- title:
--   Loops Cut: log size
-- statement:
--   The Loops Cut construction uses the log size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean#L237-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean#L237-L251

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

theorem Formalism.L2.SG.LoopsCut.log_size {k f lk Cl L A₀ ρ : ℝ} (hk1 : 1 ≤ k) (hL : 1 ≤ L) (hCl0 : 0 < Cl) (hfl : Cl * L ≤ f * lk)
    (hClA : 3 + 6 * Real.log (3 * A₀) ≤ Cl) (hA : 1 ≤ A₀) (hρ1 : 1 ≤ ρ) (hlogρ : Real.log ρ ≤ k / 8) :
    6 * Real.log (3 * (A₀ * ρ ^ 3)) ≤ k * f * lk := by sorry
