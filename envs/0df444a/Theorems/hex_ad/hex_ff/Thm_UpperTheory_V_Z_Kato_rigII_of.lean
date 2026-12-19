-- Prove2me | Theorems.hex_ad.hex_ff.Thm_UpperTheory_V_Z_Kato_rigII_of
-- name    : UpperTheory.V.Z.Kato.rigII_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:50:49.128472+00:00
-- url     : https://prove2.me/theorems/adffbfcb-504a-5185-a18a-cd2002501172
-- title:
--   Kato: rig II of
-- statement:
--   The Kato construction uses the rig II of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/ReducibleThreeDim.lean#L265-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/ReducibleThreeDim.lean#L265-L378

import Definitions.hex_58.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_UsedOf
import Definitions.hex_18.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ClsEqOne
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CoboundaryLemmaNoColumn
import Definitions.hex_8f.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsUnitPowNe
import Definitions.hex_23.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BlochKatoNonpositiveWeight
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_cb.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_KwAbs
import Definitions.hex_61.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_ReducibleThreeDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory.V.Z.Kato.ReducibleThreeDim

theorem UpperTheory.V.Z.Kato.rigII_of :
    CohInp → Af.AdVanishQ → Af.NewformAut → UpperTheory.V.Z.Kato.KatoTwo → UpperTheory.V.Z.Kato.RigII := by sorry
