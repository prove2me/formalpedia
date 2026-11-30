-- Prove2me | Theorems.hex_c2.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_dg_discrete
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.dg_discrete
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:27:30.163669+00:00
-- url     : https://prove2.me/theorems/c28b7646-3331-5cbc-9d9c-1a60f8143804
-- title:
--   B5: dg discrete
-- statement:
--   The B5 construction uses the dg discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/LatOfDiscrHolds.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/LatOfDiscrHolds.lean#L125-L138

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_95.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Jacobi
import Definitions.hex_4e.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_LatOfDiscrHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.dg_discrete (Λ : AddSubgroup ℂ) {r : ℝ} (hr : 0 < r) (H : ∀ w ∈ Λ, ‖w‖ < r → w = 0) :
    DiscreteTopology Λ := by sorry
