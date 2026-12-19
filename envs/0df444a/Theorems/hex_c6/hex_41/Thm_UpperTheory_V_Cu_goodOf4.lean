-- Prove2me | Theorems.hex_c6.hex_41.Thm_UpperTheory_V_Cu_goodOf4
-- name    : UpperTheory.V.Cu.goodOf4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:37:26.735934+00:00
-- url     : https://prove2.me/theorems/c6417b34-15c6-5c85-982c-3a6185784d92
-- title:
--   Cu: good Of4
-- statement:
--   The Cu construction uses the good Of4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/GoodOf4.lean#L53-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/GoodOf4.lean#L53-L97

import Definitions.hex_f4.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_DefsBad
import Definitions.hex_aa.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_CoefRes
import Definitions.hex_14.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_GoodOf4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Cu

theorem UpperTheory.V.Cu.goodOf4 :
    UpperTheory.V.Cu.GoodOf4 := by sorry
