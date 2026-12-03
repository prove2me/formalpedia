-- Prove2me | Theorems.hex_80.hex_af.Thm_Formalism_L2_G_prV_epsW_same
-- name    : Formalism.L2.G.prV_epsW_same
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:37.517544+00:00
-- url     : https://prove2.me/theorems/80afa014-12c1-5730-81f2-ac2ace53b941
-- title:
--   G: pr V eps W same
-- statement:
--   The G construction uses the pr V eps W same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L168-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L168-L168

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.G.prV_epsW_same : prV (E := E) w (epsW F E w) = 1 := by sorry
