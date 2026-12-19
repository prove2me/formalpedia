-- Prove2me | Theorems.hex_bc.hex_30.Thm_UpperTheory_V_Z_J_oneCharU
-- name    : UpperTheory.V.Z.J.oneCharU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:32:56.734614+00:00
-- url     : https://prove2.me/theorems/bc3063d7-f284-5c02-93a0-62c8668cdd80
-- title:
--   J: one Char U
-- statement:
--   The J construction uses the one Char U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/OneCharU.lean#L69-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/OneCharU.lean#L69-L89

import Definitions.hex_e6.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_AdmissibleUnitaryThreePoint
import Definitions.hex_52.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_PtHypU
import Definitions.hex_3f.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_OneChar
import Definitions.hex_ac.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_OneCharU
import Theorems.hex_2a.hex_83.Thm_GlobalTheory_TameQuot_exists_unram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Z.J
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing

theorem UpperTheory.V.Z.J.oneCharU :
    U3.CohInp → LemmaM → LemmaM' → LemmaP → Z.Kato.KatoTwo → Th.RigI → Th.RigII → AdmI → Aut.AutomorphyUnramifiedCoefficients → OneCharU := by sorry
