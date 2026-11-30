-- Prove2me | Theorems.hex_55.hex_e9.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_uniform_bound_one_place
-- name    : Formalism.MainNotions.BesselShellMomentBounds.theorem_B_uniform_bound_one_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:57:12.630875+00:00
-- url     : https://prove2.me/theorems/55e92fd7-3ddf-4be5-8b0c-da0d9f21fb99
-- title:
--   Bessel Shell Moment Bounds: theorem B uniform bound one place
-- statement:
--   The Bessel Shell Moment Bounds construction uses the theorem B uniform bound one place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L998-L1012
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L998-L1012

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

theorem Formalism.MainNotions.BesselShellMomentBounds.theorem_B_uniform_bound_one_place {Aw Ch Cu Cg Cg' CK : ℝ} {A : ℕ} (hCg : 2 ≤ Cg)
    (hO : OnePlace D Ch Cg (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
      (fun _ _ _ X => (∀ v, Formalism.MainNotions.OnePlaceEstimates.RngU D Cu Cg' (X.L v).lam (lamSH D.R (D.hc v))) ∧
        ∀ v, jNorm2 (X.L v) (X.f v) (X.μsec v) ≠ 0) A CK 4 0)
    (hO' : OnePlace D Ch Cg (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
      (fun _ _ _ X => ((∀ v, Formalism.MainNotions.OnePlaceEstimates.RngU D Cu Cg' (X.L v).lam (lamSH D.R (D.hc v))) ∧
        ∀ v, jNorm2 (X.L v) (X.f v) (X.μsec v) ≠ 0) ∧
        ∀ v, AllGaps (lamSH D.R (D.hc v)) (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) A CK 5
      (Aw * ((D.R.rS : ℝ) + 1) ^ 2)) : Formalism.MainNotions.OnePlaceEstimates.UniformityTheoremB D Aw Ch Cu Cg Cg' (CK + 6) := by sorry
