-- Prove2me | Theorems.hex_ac.hex_f9.Thm_UpperTheory_V_Th_oneChar
-- name    : UpperTheory.V.Th.oneChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:45:25.683013+00:00
-- url     : https://prove2.me/theorems/acf9af37-512e-534b-9a3a-01cdfe114cb2
-- title:
--   Th: one Char
-- statement:
--   The Th construction uses the one Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/OneChar.lean#L196-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/OneChar.lean#L196-L216

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_69.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDat
import Definitions.hex_10.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ULocEx
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_RingEx
import Definitions.hex_85.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelEx
import Definitions.hex_89.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelUpper
import Definitions.hex_46.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_VlenLe
import Definitions.hex_ba.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_MapReducibleThreeDim
import Definitions.hex_09.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtShape
import Definitions.hex_71.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsFlagCharactersOfUpperTriangular
import Definitions.hex_92.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdmissibleOfTypeII
import Definitions.hex_04.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CoboundaryLemmaNoColumn
import Definitions.hex_13.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsPtOf
import Definitions.hex_df.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefIndep
import Definitions.hex_3f.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_OneChar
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
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing

theorem UpperTheory.V.Th.oneChar :
    Th.InpU → Aut.AutomorphyUnramifiedCoefficients → OneChar := by sorry
