-- Prove2me | Theorems.hex_8e.hex_82.Thm_GlobalTheory_CurvRemainder_re_form_sub_le
-- name    : GlobalTheory.CurvRemainder.re_form_sub_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:55.75917+00:00
-- url     : https://prove2.me/theorems/8e82838f-a665-4fec-b830-83c49b32643b
-- title:
--   Curv Remainder: re form sub le
-- statement:
--   The Curv Remainder construction uses the re form sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L91-L95

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.re_form_sub_le {H : Matrix n n ℂ} (hH : H.PosSemidef) (x y : n → ℂ) :
    (form H (x - y) (x - y)).re ≤ 2 * ((form H x x).re + (form H y y).re) := by sorry
