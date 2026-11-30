-- Prove2me | Theorems.hex_9c.hex_0a.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_frame_bound_of_bessel_torus_consts
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.frame_bound_of_bessel_torus_consts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:56:36.052841+00:00
-- url     : https://prove2.me/theorems/9c0ac488-0b2e-5936-8d78-a5e4c4d4cd42
-- title:
--   Frame Bound From Bessel Torus: frame bound of bessel torus consts
-- statement:
--   The Frame Bound From Bessel Torus construction uses the frame bound of bessel torus consts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameBlockSums.lean#L13-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameBlockSums.lean#L13-L58

import Definitions.hex_b9.hex_ce.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPtRepTrDat
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.frame_bound_of_bessel_torus_consts (D : D7) (Ch Aw Cg Cg1 Cq C1 CardSubmodulesOfIndexLePow C2 Cs CA CQ Cb Cb1 Cb2 Cgf1 Cgf Cf : ℝ)
    (K : Formalism.MainNotions.TheoremBConstants.WeightedBoundConstants Ch Aw Cg Cg1 Cq C1 CardSubmodulesOfIndexLePow C2 Cs CA CQ Cb Cb1 Cb2 Cgf1 Cgf Cf) (hCf : 2 ≤ Cf)
    (hOB : OneBesselTor D Cgf1) : FrameBesselBound D Cgf1 Cf := by sorry
