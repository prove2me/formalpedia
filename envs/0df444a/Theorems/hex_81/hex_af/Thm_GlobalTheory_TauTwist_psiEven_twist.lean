-- Prove2me | Theorems.hex_81.hex_af.Thm_GlobalTheory_TauTwist_psiEven_twist
-- name    : GlobalTheory.TauTwist.psiEven_twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:15:27.164131+00:00
-- url     : https://prove2.me/theorems/81afc5e6-a0a3-55e1-9c0f-34176bdda02b
-- title:
--   Tau Twist: psi Even twist
-- statement:
--   The Tau Twist construction uses the psi Even twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L179-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L179-L184

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O]
variable {D : DegPre R}
variable [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t)
include ht

theorem GlobalTheory.TauTwist.psiEven_twist (w : O) (h : D.PsiEven) : (twist D w t).PsiEven := by sorry
