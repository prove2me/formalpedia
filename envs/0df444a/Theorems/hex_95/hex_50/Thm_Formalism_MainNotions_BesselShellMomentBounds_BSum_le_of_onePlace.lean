-- Prove2me | Theorems.hex_95.hex_50.Thm_Formalism_MainNotions_BesselShellMomentBounds_BSum_le_of_onePlace
-- name    : Formalism.MainNotions.BesselShellMomentBounds.BSum_le_of_onePlace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:52:58.519382+00:00
-- url     : https://prove2.me/theorems/9550b30f-be87-5dbe-89b6-383cb884c4d1
-- title:
--   Bessel Shell Moment Bounds: BSum le of one Place
-- statement:
--   The Bessel Shell Moment Bounds construction uses the BSum le of one Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L947-L983
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L947-L983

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

theorem Formalism.MainNotions.BesselShellMomentBounds.BSum_le_of_onePlace {Ch Cg dist CK p : ℝ} {P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop}
    {A e : ℕ} (hCg : 2 ≤ Cg) (he : 1 ≤ e) (hO : OnePlace D Ch Cg dist P A CK e p)
    (T T' : ℕ) (b : ℝ) (X : BData D Ch Cg T T' b dist) (hP : P T T' b X) :
    BSumRot D X (fun γ => normWt D T T' γ ^ p) ≤
      ENNReal.ofReal (Real.exp ((CK + 6) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e * (Fintype.card D.what₂.Tau : ℝ) *
        Real.log b)) * jSqG D X := by sorry
