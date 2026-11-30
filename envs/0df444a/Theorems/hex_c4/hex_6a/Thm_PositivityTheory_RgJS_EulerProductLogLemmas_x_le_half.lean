-- Prove2me | Theorems.hex_c4.hex_6a.Thm_PositivityTheory_RgJS_EulerProductLogLemmas_x_le_half
-- name    : PositivityTheory.RgJS.EulerProductLogLemmas.x_le_half
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:08:29.295931+00:00
-- url     : https://prove2.me/theorems/c46a11cc-0eed-4b55-9321-04a85bfa5057
-- title:
--   Euler Product Log Lemmas: x le half
-- statement:
--   The Euler Product Log Lemmas construction uses the x le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/EulerLogarithms/EulerProductLogBound.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/EulerLogarithms/EulerProductLogBound.lean#L38-L44

import Definitions.hex_17.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_NewtonLow
import Definitions.hex_68.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_EulerLogarithms_EulerProductLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.EulerProductLogLemmas
variable {W : Type} {A B : Type} [Fintype A] [Fintype B]

theorem PositivityTheory.RgJS.EulerProductLogLemmas.x_le_half {q : W → ℕ} {s : ℂ} (hq : ∀ w, 2 ≤ q w) (hs : 2 < s.re) (w : W) :
    (q w : ℝ) ^ (1 - s.re) ≤ 1 / 2 := by sorry
