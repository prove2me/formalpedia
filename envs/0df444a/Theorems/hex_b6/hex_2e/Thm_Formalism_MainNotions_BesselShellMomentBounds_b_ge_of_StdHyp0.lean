-- Prove2me | Theorems.hex_b6.hex_2e.Thm_Formalism_MainNotions_BesselShellMomentBounds_b_ge_of_StdHyp0
-- name    : Formalism.MainNotions.BesselShellMomentBounds.b_ge_of_StdHyp0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:53:08.511306+00:00
-- url     : https://prove2.me/theorems/b62e5766-349e-5ac5-93d8-aeb09350cb6e
-- title:
--   Bessel Shell Moment Bounds: b ge of Std Hyp0
-- statement:
--   The Bessel Shell Moment Bounds construction uses the b ge of Std Hyp0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L889-L919
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L889-L919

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
variable {D}

theorem Formalism.MainNotions.BesselShellMomentBounds.b_ge_of_StdHyp0 {Ch Cg : ℝ} {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {u u' : Fin k → ℝ} {T T' ka b : ℝ} (hk : 1 ≤ k) (h : StdHyp0 Ch Cg k r ε lam u u' T T' ka b) :
    Cg * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ b := by sorry
