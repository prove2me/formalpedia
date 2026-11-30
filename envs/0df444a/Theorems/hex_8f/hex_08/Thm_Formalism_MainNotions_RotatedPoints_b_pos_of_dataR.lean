-- Prove2me | Theorems.hex_8f.hex_08.Thm_Formalism_MainNotions_RotatedPoints_b_pos_of_dataR
-- name    : Formalism.MainNotions.RotatedPoints.b_pos_of_dataR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:54.905305+00:00
-- url     : https://prove2.me/theorems/8f08ffab-38cc-553e-93ee-ebe623442178
-- title:
--   Rotated Points: b pos of data R
-- statement:
--   The Rotated Points construction uses the b pos of data R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L91-L105

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.RotatedPoints
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
variable (D)
variable {D}

theorem Formalism.MainNotions.RotatedPoints.b_pos_of_dataR {Ch Cg dist : ℝ} {T T' : ℕ} {b : ℝ} (hCg : 2 ≤ Cg) (X : BData D Ch Cg T T' b dist)
    (v : D.what₂.Tau) : 0 < b := by sorry
