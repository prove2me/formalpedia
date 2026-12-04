-- Prove2me | Theorems.hex_89.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_vector_family_iff_parts
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_vector_family_iff_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:56:42.069154+00:00
-- url     : https://prove2.me/theorems/89cb4a62-7540-59de-90a1-eec350ab9303
-- title:
--   Integral Lattice Density: theta vector family iff parts
-- statement:
--   The Integral Lattice Density construction uses the theta vector family iff parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PFamily.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PFamily.lean#L33-L35

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_vector_family_iff_parts (D : D7) (T : Tor D) (e : FamE D) : vec22 D T e ↔ NonzeroThetaVectorFamily D T e ∧ TaylorCoeffsInNumberField D e := by sorry
