-- Prove2me | Theorems.hex_7d.hex_92.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coord_smul_gen
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.coord_smul_gen
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:44:55.056808+00:00
-- url     : https://prove2.me/theorems/7d92a70f-c801-42c1-a9fd-cba428bba4e1
-- title:
--   Etale Weight Gaps: coord smul gen
-- statement:
--   The Etale Weight Gaps construction uses the coord smul gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsPowSmulMemBall.lean#L363-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsPowSmulMemBall.lean#L363-L364

import Mathlib
import Definitions.hex_43.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsPowSmulMemBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (A : Type*) [CommRing A] [Algebra O A]
variable {O A}
attribute [instance] IsDVRAt.isDomain IsDVRAt.isDVR
variable {V : Type*} [AddCommGroup V] [Module A V]

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.coord_smul_gen {e : V} (he : IsGen A e) (a : A) : coord e (a • e) = a := by sorry
