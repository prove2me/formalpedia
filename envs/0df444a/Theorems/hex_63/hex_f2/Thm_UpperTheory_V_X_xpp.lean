-- Prove2me | Theorems.hex_63.hex_f2.Thm_UpperTheory_V_X_xpp
-- name    : UpperTheory.V.X.xpp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:33.288289+00:00
-- url     : https://prove2.me/theorems/63f2a330-ad44-57f3-a12d-7e731643ba1c
-- title:
--   X: xpp
-- statement:
--   The X construction uses the xpp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/Xpp.lean#L11-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/Xpp.lean#L11-L84

import Definitions.hex_0d.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_DirGPowOne
import Definitions.hex_7d.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcVanOf
import Definitions.hex_00.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUnrOf
import Definitions.hex_d8.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcXppOf
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_2b.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_Xpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.X

theorem UpperTheory.V.X.xpp :
    CorX → UnitaryThreeInertia.HostXpp := by sorry
