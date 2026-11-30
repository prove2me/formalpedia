-- Prove2me | Theorems.hex_53.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_one_mem_ideal_mul_inverse
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.one_mem_ideal_mul_inverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:21:55.747259+00:00
-- url     : https://prove2.me/theorems/5340280c-f29e-58ed-8f59-01e72d2149b1
-- title:
--   SD: one mem ideal mul inverse
-- statement:
--   The SD construction uses the one mem ideal mul inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L40-L44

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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.one_mem_ideal_mul_inverse :
    (1 : D.host.E) ∈ (D.host.𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) *
      D.host.AA0 := by sorry
