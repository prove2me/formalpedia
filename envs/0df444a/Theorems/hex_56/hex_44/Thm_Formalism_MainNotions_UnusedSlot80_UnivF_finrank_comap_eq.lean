-- Prove2me | Theorems.hex_56.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_finrank_comap_eq
-- name    : Formalism.MainNotions.UnusedSlot80.UnivF.finrank_comap_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:49:22.554785+00:00
-- url     : https://prove2.me/theorems/5644a9a3-d5f9-49e3-948d-46e5f199adea
-- title:
--   Univ F: finrank comap eq
-- statement:
--   The Univ F construction uses the finrank comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L760-L767
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L760-L767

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
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.UnusedSlot80.UnivF.finrank_comap_eq {LL X Y : Type} [Field LL] [AddCommGroup X] [Module LL X]
    [AddCommGroup Y] [Module LL Y] (Φ : X →ₗ[LL] Y) (hΦ : Function.Injective Φ)
    (Z : Submodule LL Y) (hZ : Z ≤ LinearMap.range Φ) :
    finrank LL ↥(Z.comap Φ) = finrank LL ↥Z := by sorry
