-- Prove2me | Theorems.hex_7d.hex_d4.Thm_UpperTheory_V_U3_propGK
-- name    : UpperTheory.V.U3.propGK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:37.986182+00:00
-- url     : https://prove2.me/theorems/7dd4badf-04b8-5683-8653-cc2413fc5e58
-- title:
--   U3: prop GK
-- statement:
--   The U3 construction uses the prop GK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/OrbEquiv.lean#L111-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/OrbEquiv.lean#L111-L173

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_95.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdFacts
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbFacts
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_4a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreLast
import Definitions.hex_be.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_OrbEquiv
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

theorem UpperTheory.V.U3.propGK :
    Af.CongruenceNumberRankThree → OneChar → PropGK := by sorry
