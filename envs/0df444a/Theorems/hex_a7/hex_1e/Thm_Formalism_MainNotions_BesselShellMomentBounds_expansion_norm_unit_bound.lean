-- Prove2me | Theorems.hex_a7.hex_1e.Thm_Formalism_MainNotions_BesselShellMomentBounds_expansion_norm_unit_bound
-- name    : Formalism.MainNotions.BesselShellMomentBounds.expansion_norm_unit_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:43.115111+00:00
-- url     : https://prove2.me/theorems/a71ef8a7-e7d1-5232-9d87-af72a8875893
-- title:
--   Bessel Shell Moment Bounds: expansion norm unit bound
-- statement:
--   The Bessel Shell Moment Bounds construction uses the expansion norm unit bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1469-L1557
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1469-L1557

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
open MeasureTheory Finset
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.expansion_norm_unit_bound (D : D7) (Ch Cg Cq Cb : ℝ) (hCg : 1 ≤ Cg) (hM : JMeas D) (hX : ExFam D Ch Cg Cq)
    (hE : Formalism.MainNotions.OnePlaceEstimates.BesselExpansionCoefficientSum D Ch Cg Cq Cb)
    (L : LocBessel D.R.k D.R.rS) (f0 : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp))
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ)
    (hκ : κ = 1 ∨ κ = ka) (hL : LocOk0 D Ch Cg L L.lam ka b κ) (hR : Formalism.MainNotions.OnePlaceEstimates.GapAndSizeRange D Cg Cq L p)
    (hf : IsKFinCoefH L.σ f0) (hsec : IsSection D.R.k D.R.rS L.z L.z' μsec) (h1 : jNorm2 L f0 μsec = 1)
    (hb : 0 < b) (α : Fin (D.R.rS + 1) → ℕ) (hα : ∑ l, α l ≤ p) :
    jNorm2W L f0 μsec (Dpow α) ≤
      ENNReal.ofReal (b ^ (2 * Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (∑ l, α l : ℕ))) := by sorry
