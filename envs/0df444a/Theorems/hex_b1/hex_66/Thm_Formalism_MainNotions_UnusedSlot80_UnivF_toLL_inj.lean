-- Prove2me | Theorems.hex_b1.hex_66.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_toLL_inj
-- name    : Formalism.MainNotions.UnusedSlot80.UnivF.toLL_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:40:09.214588+00:00
-- url     : https://prove2.me/theorems/b1666690-dac3-5393-a4d1-469d85a9b975
-- title:
--   Univ F: to LL inj
-- statement:
--   The Univ F construction uses the to LL inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L55-L58

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable (LL : Type*) [Field LL] [Algebra O LL] [IsFractionRing O LL]

theorem Formalism.MainNotions.UnusedSlot80.UnivF.toLL_inj (d : ℕ) : Function.Injective (toLL (O := O) LL d) := by sorry
