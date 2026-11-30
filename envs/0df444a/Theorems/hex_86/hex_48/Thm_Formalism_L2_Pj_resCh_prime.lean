-- Prove2me | Theorems.hex_86.hex_48.Thm_Formalism_L2_Pj_resCh_prime
-- name    : Formalism.L2.Pj.resCh_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:31:52.498797+00:00
-- url     : https://prove2.me/theorems/8648d035-4339-5c1c-927b-b9ddb83da649
-- title:
--   Pj: res Ch prime
-- statement:
--   The Pj construction uses the res Ch prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ResChPrime.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ResChPrime.lean#L54-L61

import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} (Q : Par D)

theorem Formalism.L2.Pj.resCh_prime {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) : (WeightAlgebra.resCh la).Prime := by sorry
