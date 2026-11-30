-- Prove2me | Theorems.hex_b6.hex_71.Thm_GlobalTheory_CurvRemainder_re_form_swap
-- name    : GlobalTheory.CurvRemainder.re_form_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:38:46.984242+00:00
-- url     : https://prove2.me/theorems/b6718ce1-17a2-52b5-9c68-970e31a13dc6
-- title:
--   Curv Remainder: re form swap
-- statement:
--   The Curv Remainder construction uses the re form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L23-L25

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

theorem GlobalTheory.CurvRemainder.re_form_swap {H : Matrix n n ℂ} (hH : H.IsHermitian) (x y : n → ℂ) :
    (form H y x).re = (form H x y).re := by sorry
