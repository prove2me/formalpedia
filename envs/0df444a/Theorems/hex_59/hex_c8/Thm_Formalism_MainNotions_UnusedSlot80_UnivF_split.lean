-- Prove2me | Theorems.hex_59.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_split
-- name    : Formalism.MainNotions.UnusedSlot80.UnivF.split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:39:28.637586+00:00
-- url     : https://prove2.me/theorems/59c85519-2368-59dd-b6e9-a8c7a6260813
-- title:
--   Univ F: split
-- statement:
--   The Univ F construction uses the split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L84-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L84-L314

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split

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
variable {LL}
variable (LL)

theorem Formalism.MainNotions.UnusedSlot80.UnivF.split (d : ℕ) (U V : Submodule LL (Fin d → LL)) :
    ∃ (d' : ℕ) (g : Basis (Fin d') O (Fin d → O)) (R : Finset (Fin d')),
      R.card + finrank LL U ≤ d + finrank LL V ∧
      (∀ k ∉ R, toLL LL d (g k) ∈ U) ∧
      V ≤ span LL ((fun k => toLL LL d (g k)) '' (R : Set (Fin d'))) := by sorry
