-- Prove2me | Theorems.hex_9d.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_link_of_nonzero_delta
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_link_of_nonzero_delta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:58:03.031148+00:00
-- url     : https://prove2.me/theorems/9d253d25-af96-5db9-a425-5b5bd7b65fe4
-- title:
--   Integral Lattice Density: base link of nonzero delta
-- statement:
--   The Integral Lattice Density construction uses the base link of nonzero delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/LinkThetaStatementFamily.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/LinkThetaStatementFamily.lean#L79-L80

import Mathlib
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_link_of_nonzero_delta : LinkBaseRec := by sorry
