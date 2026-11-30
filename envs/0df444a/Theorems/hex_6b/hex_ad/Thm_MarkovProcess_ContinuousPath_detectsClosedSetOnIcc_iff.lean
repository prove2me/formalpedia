-- Prove2me | Theorems.hex_6b.hex_ad.Thm_MarkovProcess_ContinuousPath_detectsClosedSetOnIcc_iff
-- name    : MarkovProcess.ContinuousPath.detectsClosedSetOnIcc_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T08:30:47.12583+00:00
-- url     : https://prove2.me/theorems/6badad79-d1d6-4c5a-ae60-3739e34fed1e
-- title:
--   MarkovProcess: detectsClosedSetOnIcc_iff
-- statement:
--   Source-faithful Lean theorem from Scott Armstrong's MarkovProcess formalisation. The exact hypotheses and mathematical conclusion appear in the formal statement.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_5f.hex_a9.Def_MarkovProcess_V3H_Path_Basic_736b8012
import Definitions.hex_06.hex_10.Def_MarkovProcess_V3H_Path_ClosedSetDetection_642089d8
import Definitions.hex_f1.hex_28.Def_MarkovProcess_V3H_Time_CountableDenseTime_721ef7df
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-! # Detecting closed sets from countably many path coordinates -/

open MeasureTheory Set

namespace MarkovProcess

noncomputable section

namespace ContinuousPath

variable {alpha : Type*} [PseudoMetricSpace alpha]

























variable [MeasurableSpace alpha] [BorelSpace alpha]





end ContinuousPath

end
end MarkovProcess


open MarkovProcess
open MarkovProcess.ContinuousPath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-! # Detecting closed sets from countably many path coordinates -/

open MeasureTheory Set




variable {alpha : Type*} [PseudoMetricSpace alpha]



















open MarkovProcess.ContinuousPath in

theorem MarkovProcess.ContinuousPath.detectsClosedSetOnIcc_iff
    (u t : NNReal) (hut : u ≤ t) (F : Set alpha) (hF : IsClosed F)
    (f : C(Set.Icc u t, alpha)) :
    DetectsClosedSetOnIcc u t hut F f ↔ ∃ s : Set.Icc u t, f s ∈ F := by sorry
