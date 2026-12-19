-- Prove2me | Theorems.hex_b6.hex_d0.Thm_UpperTheory_quadratic_field_split_prime_two_places
-- name    : UpperTheory.quadratic_field_split_prime_two_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:41:37.000765+00:00
-- url     : https://prove2.me/theorems/b6d07896-eae4-518a-8f7a-bf763dfca5ec
-- title:
--   Upper Theory: quadratic field split prime two places
-- statement:
--   The Upper Theory construction uses the quadratic field split prime two places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/QuadraticFieldSplitPrimeTwoPlaces.lean#L44-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/QuadraticFieldSplitPrimeTwoPlaces.lean#L44-L114

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_75.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticFieldSplitPrimeTwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.S2
open scoped Pointwise

theorem UpperTheory.quadratic_field_split_prime_two_places :
    UpperTheory.V.Sd.S2.QuadSplit := by sorry
