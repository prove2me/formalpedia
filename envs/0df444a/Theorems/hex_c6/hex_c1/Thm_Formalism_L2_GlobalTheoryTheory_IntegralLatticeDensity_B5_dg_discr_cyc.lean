-- Prove2me | Theorems.hex_c6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_dg_discr_cyc
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.dg_discr_cyc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:47.790232+00:00
-- url     : https://prove2.me/theorems/c6c1edad-2ce2-573b-b328-7e83039f493e
-- title:
--   B5: dg discr cyc
-- statement:
--   The B5 construction uses the dg discr cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/LatOfDiscrHolds.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/LatOfDiscrHolds.lean#L71-L88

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.dg_discr_cyc (v : ℂ) : Formalism.MainNotions.TaylorLogMetric.discr (AddSubgroup.zmultiples v) = 0 := by sorry
