-- Prove2me | Theorems.hex_54.hex_2e.Thm_Formalism_MainNotions_RotatedPoints_onePlaceR_of_exp
-- name    : Formalism.MainNotions.RotatedPoints.onePlaceR_of_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:42.857914+00:00
-- url     : https://prove2.me/theorems/542e7d3c-bd35-5fbe-953e-18bc4246306c
-- title:
--   Rotated Points: one Place R of exp
-- statement:
--   The Rotated Points construction uses the one Place R of exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L107-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L107-L145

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

theorem Formalism.MainNotions.RotatedPoints.onePlaceR_of_exp {Ch Cg dist dist' C1 C2 p : ℝ} {A e : ℕ} {P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop}
    (hCg : 2 ≤ Cg) (hQ : QExpAtR D Ch Cg dist P dist' A C1 e p) (hB : BpRealR D Ch Cg dist' A C2 e) :
    OnePlaceR D Ch Cg dist P A (2 * C1 + C2) e p := by sorry
