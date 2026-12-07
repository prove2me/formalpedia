-- Prove2me | Theorems.hex_a6.hex_b5.Thm_UpperTheory_V_Odd_thmBcFree_of
-- name    : UpperTheory.V.Odd.thmBcFree_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:56:32.88105+00:00
-- url     : https://prove2.me/theorems/a6b57498-8bda-5b64-a458-993453491cdc
-- title:
--   Odd: thm Bc Free of
-- statement:
--   The Odd construction uses the thm Bc Free of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ThmBcOfPsiBound.lean#L295-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ThmBcOfPsiBound.lean#L295-L295

import Definitions.hex_37.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_KillPow
import Definitions.hex_81.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LenPow
import Definitions.hex_85.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_Imports
import Definitions.hex_24.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActEx
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ProdVal
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
import Definitions.hex_29.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DegExistsLift
import Mathlib
import Definitions.hex_b6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ThmBcOfPsiBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
open UpperTheory UpperTheory.V UpperTheory.V.Odd

theorem UpperTheory.V.Odd.thmBcFree_of (h : PsiBound) : ThmBcFree := by sorry
