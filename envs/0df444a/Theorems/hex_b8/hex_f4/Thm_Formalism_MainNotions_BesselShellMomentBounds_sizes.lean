-- Prove2me | Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
-- name    : Formalism.MainNotions.BesselShellMomentBounds.sizes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:52:44.514062+00:00
-- url     : https://prove2.me/theorems/b8f4eacd-b529-5f55-a7cb-e979f955dee3
-- title:
--   Bessel Shell Moment Bounds: sizes
-- statement:
--   The Bessel Shell Moment Bounds construction uses the sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2100-L2128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2100-L2128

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
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.sizes (D : D7) (Ch Cg : ℝ) (hCg : 1 ≤ Cg) (L : LocBessel D.R.k D.R.rS)
    (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (hLoc : LocOk0 D Ch Cg L lam0 ka b ka)
    (hbv : Cg * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv) (hSh : ShapeS L.u lam0 bv) :
    (2 : ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ∧ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ≤ bv ∧ bv ≤ b ∧ 0 < ka ∧
      ka⁻¹ ≤ b ^ Ch ∧ 1 ≤ Tz D.R.k D.R.rS L.z := by sorry
