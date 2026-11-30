-- Prove2me | Theorems.hex_cd.hex_42.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_nonneg_of_rep
-- name    : Formalism.MainNotions.BesselShellMomentBounds.GPoint_nonneg_of_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:04:10.2977+00:00
-- url     : https://prove2.me/theorems/cd427f98-b2f6-4e3d-a45d-f7da3957e65b
-- title:
--   Bessel Shell Moment Bounds: GPoint nonneg of rep
-- statement:
--   The Bessel Shell Moment Bounds construction uses the GPoint nonneg of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L690-L696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L690-L696

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)

theorem Formalism.MainNotions.BesselShellMomentBounds.GPoint_nonneg_of_rep {k r : ℕ} (L : LocBessel k r) (γ : Point ℂ (r + 1)) (g : Mx k r) (h : IsPtRep L γ g) :
    0 ≤ Gpt (Tz k r L.z) (Tz k r L.z') γ := by sorry
