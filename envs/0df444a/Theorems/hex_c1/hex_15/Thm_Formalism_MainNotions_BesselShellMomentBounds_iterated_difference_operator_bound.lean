-- Prove2me | Theorems.hex_c1.hex_15.Thm_Formalism_MainNotions_BesselShellMomentBounds_iterated_difference_operator_bound
-- name    : Formalism.MainNotions.BesselShellMomentBounds.iterated_difference_operator_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:59:27.968559+00:00
-- url     : https://prove2.me/theorems/c1154819-2211-5515-9400-0ced89e0e015
-- title:
--   Bessel Shell Moment Bounds: iterated difference operator bound
-- statement:
--   The Bessel Shell Moment Bounds construction uses the iterated difference operator bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1054-L1126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1054-L1126

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.P Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.iterated_difference_operator_bound (V P Λ : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup P] (jh : P → V) (Dop : Λ → Module.End ℂ V)
    (wt : Λ → ℕ) (N1 : P → ℕ) (Gam : ℝ) (Rad : ℕ) (hGam : 0 ≤ Gam)
    (hN1 : ∀ x y, N1 (x + y) ≤ N1 x + N1 y) (hN10 : N1 0 = 0)
    (hstep : ∀ μ l, N1 μ + wt l ≤ Rad → ∃ a : P →₀ ℂ, Dop l (jh μ) = a.sum (fun ν c => c • jh (μ + ν)) ∧
      (a.sum fun _ c => ‖c‖) ≤ Gam ∧ ∀ ν ∈ a.support, N1 ν ≤ wt l) :
    ∀ (μ : P) (al : List Λ), N1 μ + (al.map wt).sum ≤ Rad →
      ∃ a : P →₀ ℂ, (al.map Dop).prod (jh μ) = a.sum (fun ν c => c • jh (μ + ν)) ∧
        (a.sum fun _ c => ‖c‖) ≤ Gam ^ al.length ∧ ∀ ν ∈ a.support, N1 ν ≤ (al.map wt).sum := by sorry
