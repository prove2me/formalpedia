-- Prove2me | Theorems.hex_d7.hex_fc.Thm_UpperTheory_V_SmallClassNumbers_bound_of
-- name    : UpperTheory.V.SmallClassNumbers.bound_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:15.103551+00:00
-- url     : https://prove2.me/theorems/d7fc64e5-fb76-54e0-81f5-427c7a16d050
-- title:
--   Small Class Numbers: bound of
-- statement:
--   The Small Class Numbers construction uses the bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/ClassNumberThree.lean#L88-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/ClassNumberThree.lean#L88-L111

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_b3.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_KstarRam
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers

theorem UpperTheory.V.SmallClassNumbers.bound_of (hG : U3.CorGK) : Bound := by sorry
