-- Prove2me | Theorems.hex_c3.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThIndep_of_IopIso
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThIndep_of_IopIso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:51:26.155492+00:00
-- url     : https://prove2.me/theorems/c36bd045-d1b7-5d6c-9e36-56bd604bd54f
-- title:
--   Integral Lattice Density: Link Th Indep of Iop Iso
-- statement:
--   The Integral Lattice Density construction uses the Link Th Indep of Iop Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DeterminantNormOneOfUnitDisc.lean#L414-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DeterminantNormOneOfUnitDisc.lean#L414-L418

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThIndep_of_IopIso
    (hI : ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      IopIso D (tor0 D cc δ)) :
    LinkThIndep := by sorry
