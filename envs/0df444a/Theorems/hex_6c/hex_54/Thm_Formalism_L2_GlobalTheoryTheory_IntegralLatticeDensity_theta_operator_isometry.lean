-- Prove2me | Theorems.hex_6c.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_operator_isometry
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_operator_isometry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:40.392093+00:00
-- url     : https://prove2.me/theorems/6c54cd01-94fa-5f2e-add6-5ce7879a6642
-- title:
--   Integral Lattice Density: theta operator isometry
-- statement:
--   The Integral Lattice Density construction uses the theta operator isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PThIndep.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PThIndep.lean#L13-L15

import Mathlib
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_operator_isometry : ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ,
    IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IopIso D (tor0 D cc δ) := by sorry
