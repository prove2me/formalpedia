-- Prove2me | Theorems.hex_73.hex_d2.Thm_UpperTheory_V_Z_Kato_Joint_thP
-- name    : UpperTheory.V.Z.Kato.Joint.thP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:05:23.823547+00:00
-- url     : https://prove2.me/theorems/73d21b7d-b5d3-511f-b717-acf56d34fb7b
-- title:
--   Joint: th P
-- statement:
--   The Joint construction uses the th P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/CgpTrans.lean#L47-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/CgpTrans.lean#L47-L106

import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ChiQuadAlt
import Definitions.hex_d7.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_CgpTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4 GlobalTheory.LambdaValuationPowers
open scoped Matrix MatrixGroups TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Z.Kato.Joint.thP : ThP := by sorry
