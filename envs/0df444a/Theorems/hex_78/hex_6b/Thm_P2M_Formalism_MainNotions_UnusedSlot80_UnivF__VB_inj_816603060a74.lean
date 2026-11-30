-- Prove2me | Theorems.hex_78.hex_6b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_inj_816603060a74
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_inj_816603060a74
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:30:45.075392+00:00
-- url     : https://prove2.me/theorems/786b0dd7-5e95-59db-b3e9-1c98f3702543
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ F  VB inj 816603060a74: P2 M Formalism Main Notions Unused Slot80 Univ F  VB inj 816603060a74
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ F  VB inj 816603060a74 construction uses the P2 M Formalism Main Notions Unused Slot80 Univ F  VB inj 816603060a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L349-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L349-L358

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_a0.hex_71.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_inj_5aeb14d3b3f7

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Submodule
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_inj_816603060a74 : Function.Injective (φVB PD (LL := LL) (V := V)) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivF».«φVB_inj» := P2M_Formalism_MainNotions_UnusedSlot80_UnivF__VB_inj_816603060a74
