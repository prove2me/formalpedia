-- Prove2me | Theorems.hex_b2.hex_0f.Thm_Formalism_L2_not_above
-- name    : Formalism.L2.not_above
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:41.706852+00:00
-- url     : https://prove2.me/theorems/b20f7111-f491-5a6f-adcf-684a41e37b67
-- title:
--   L2: not above
-- statement:
--   The L2 construction uses the not above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdB.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdB.lean#L90-L98

import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_50.hex_e5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverVal
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End Polynomial
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.not_above {l : ℕ} {Q : Finset (PlE D.host)} {v : PlE D.host} {k : ℕ} (hvk : GenAt D l Q v k)
    (s : SplitPlace D.host.E) (hc : IsConjPl D.host v s.w) : ¬ s.Above l := by sorry
