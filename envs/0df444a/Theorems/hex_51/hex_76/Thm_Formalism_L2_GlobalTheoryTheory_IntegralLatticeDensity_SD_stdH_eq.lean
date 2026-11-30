-- Prove2me | Theorems.hex_51.hex_76.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_stdH_eq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.stdH_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:04:41.585314+00:00
-- url     : https://prove2.me/theorems/5176102c-60c3-58e7-8083-b074edc29bc5
-- title:
--   SD: std H eq
-- statement:
--   The SD construction uses the std H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L48-L52

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
variable {D}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.stdH_eq {N : ℕ} (x y : Fin N → D.host.E) :
    (letI := D.host.cmStar; stdH D.host.E N x y) = ∑ i, D.host.conj (x i) * y i := by sorry
