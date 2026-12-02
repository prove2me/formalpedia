-- Prove2me | Theorems.hex_87.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_exists_periodPair_of_isLat
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.exists_periodPair_of_isLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:48.57449+00:00
-- url     : https://prove2.me/theorems/8778fd29-1368-5b41-840f-bb7a7d7ccfc4
-- title:
--   B5: exists period Pair of is Lat
-- statement:
--   The B5 construction uses the exists period Pair of is Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/ExistsPeriodPairOfIsLat.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/ExistsPeriodPairOfIsLat.lean#L12-L40

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.exists_periodPair_of_isLat (Λ : AddSubgroup ℂ) (hΛ : IsLat Λ) :
    ∃ L : PeriodPair, (L.lattice : Set ℂ) = Λ := by sorry
