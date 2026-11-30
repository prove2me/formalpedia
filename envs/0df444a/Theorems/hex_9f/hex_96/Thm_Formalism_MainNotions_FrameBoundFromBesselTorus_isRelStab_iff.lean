-- Prove2me | Theorems.hex_9f.hex_96.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isRelStab_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.isRelStab_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:27:07.389433+00:00
-- url     : https://prove2.me/theorems/9f966a9b-a02c-5dbe-b0b8-b4b71f5d92b2
-- title:
--   Frame Bound From Bessel Torus: is Rel Stab iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the is Rel Stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L147-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L147-L161

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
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
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.isRelStab_iff (hκ : 0 < κ) (hτ : 0 < τ) (L L₁ : LocBessel k r) (hz : inWb k r L.z) (hz' : inWb k r L.z')
    (e1 : L₁.z = (τ : ℂ) • L.z) (e2 : L₁.z' = (τ : ℂ) • L.z') (e3 : L₁.c = (κ : ℂ) * L.c) (g : Mx k r) :
    IsRelStab L₁ (cj k r κ τ g) ↔ IsRelStab L g := by sorry
