-- Prove2me | Theorems.hex_6b.hex_84.Thm_P2M_Formalism_MainNotions_LiftingTheory_h3__add_a090dc55247c
-- name    : P2M_Formalism_MainNotions_LiftingTheory_h3__add_a090dc55247c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:59.733555+00:00
-- url     : https://prove2.me/theorems/6b8423f9-9c6d-54d1-89d9-b6a34d0e7153
-- title:
--   P2 M Formalism Main Notions Lifting Theory h3  add a090dc55247c: P2 M Formalism Main Notions Lifting Theory h3  add a090dc55247c
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory h3  add a090dc55247c construction uses the P2 M Formalism Main Notions Lifting Theory h3  add a090dc55247c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L624-L626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L624-L626

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]

theorem P2M_Formalism_MainNotions_LiftingTheory_h3__add_a090dc55247c {d : ℕ} (b : Fin d → D) (y y' : Fin d → O) :
    h3β b (y + y') = h3β b y + h3β b y' := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«h3β_add» := P2M_Formalism_MainNotions_LiftingTheory_h3__add_a090dc55247c
