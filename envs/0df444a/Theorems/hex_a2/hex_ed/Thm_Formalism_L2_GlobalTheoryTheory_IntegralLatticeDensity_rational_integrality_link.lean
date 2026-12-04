-- Prove2me | Theorems.hex_a2.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_rational_integrality_link
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.rational_integrality_link
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:22:15.558051+00:00
-- url     : https://prove2.me/theorems/a2edf8b1-47b9-5133-ae16-0320f53a827c
-- title:
--   Integral Lattice Density: rational integrality link
-- statement:
--   The Integral Lattice Density construction uses the rational integrality link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/LinkThetaStatementFamily.lean#L82-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/LinkThetaStatementFamily.lean#L82-L105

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.rational_integrality_link : LinkQInt := by sorry
