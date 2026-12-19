-- Prove2me | Theorems.hex_b8.hex_b9.Thm_UpperTheory_V_Z_Kato_Joint_smSys
-- name    : UpperTheory.V.Z.Kato.Joint.smSys
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:56:30.171049+00:00
-- url     : https://prove2.me/theorems/b8b93dc2-9b70-515d-9bd6-765ed51f46bd
-- title:
--   Joint: sm Sys
-- statement:
--   The Joint construction uses the sm Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SmNormNat.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SmNormNat.lean#L132-L135

import Definitions.hex_30.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ChiFixAlt
import Definitions.hex_b6.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SmNormNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix

theorem UpperTheory.V.Z.Kato.Joint.smSys : UpperTheory.V.Z.Kato.Joint.SmSys := by sorry
