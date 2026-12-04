-- Prove2me | Theorems.hex_a4.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_exists
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_linkage_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:59:57.360893+00:00
-- url     : https://prove2.me/theorems/a4174675-3760-57e2-9a1e-17e92b33ce75
-- title:
--   Integral Lattice Density: base linkage exists
-- statement:
--   The Integral Lattice Density construction uses the base linkage exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L191-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L191-L191

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_linkage_exists : LinkBaseEx := by sorry
