-- Prove2me | Theorems.hex_a0.hex_73.Thm_GlobalTheory_TauTwist_val_canGen
-- name    : GlobalTheory.TauTwist.val_canGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:40.385273+00:00
-- url     : https://prove2.me/theorems/a0735124-faf5-5f03-8324-935dea44735c
-- title:
--   Tau Twist: val can Gen
-- statement:
--   The Tau Twist construction uses the val can Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L87-L89

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc

theorem GlobalTheory.TauTwist.val_canGen (y y' : D.X) (T : Over (Sp R)) {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (canGen hc y y') (toUnit T).left z J = cubN (th D z J) n 1 (cP D T y) (cP D T y') ^ n := by sorry
