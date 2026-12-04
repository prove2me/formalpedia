-- Prove2me | Theorems.hex_d5.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_isometry_linkage_at_split_prime
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.isometry_linkage_at_split_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:19:18.525149+00:00
-- url     : https://prove2.me/theorems/d5d01c32-9b1b-5515-81cf-dfb5b6889dfa
-- title:
--   Integral Lattice Density: isometry linkage at split prime
-- statement:
--   The Integral Lattice Density construction uses the isometry linkage at split prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L189-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L189-L189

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.isometry_linkage_at_split_prime : LinkIsoP := by sorry
