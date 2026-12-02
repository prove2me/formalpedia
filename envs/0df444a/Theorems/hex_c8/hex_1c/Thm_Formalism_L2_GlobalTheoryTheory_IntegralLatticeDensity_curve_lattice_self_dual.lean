-- Prove2me | Theorems.hex_c8.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_curve_lattice_self_dual
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.curve_lattice_self_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:41.429052+00:00
-- url     : https://prove2.me/theorems/c81c868f-fe7e-5a2e-95ff-46d27d25dbb7
-- title:
--   Integral Lattice Density: curve lattice self dual
-- statement:
--   The Integral Lattice Density construction uses the curve lattice self dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L563-L622
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L563-L622

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.curve_lattice_self_dual : CurveSelfDualRec := by sorry
