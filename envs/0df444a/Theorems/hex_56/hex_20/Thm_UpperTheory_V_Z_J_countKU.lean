-- Prove2me | Theorems.hex_56.hex_20.Thm_UpperTheory_V_Z_J_countKU
-- name    : UpperTheory.V.Z.J.countKU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:38:02.735168+00:00
-- url     : https://prove2.me/theorems/56207d10-7486-5a31-b05d-8ffd854d47c5
-- title:
--   J: count KU
-- statement:
--   The J construction uses the count KU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/CountKU.lean#L13-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/CountKU.lean#L13-L77

import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_LevelKU
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CountSys
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_KlevThree
import Definitions.hex_73.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_EventuallyNotMem
import Definitions.hex_dd.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatK
import Definitions.hex_04.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PureK
import Definitions.hex_2e.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IntK
import Definitions.hex_5e.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IsoOfFrob
import Definitions.hex_82.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_CountKU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.J
open GlobalTheory.CuspRep

theorem UpperTheory.V.Z.J.countKU :
    Af.Hypotheses₂ → CountKU := by sorry
