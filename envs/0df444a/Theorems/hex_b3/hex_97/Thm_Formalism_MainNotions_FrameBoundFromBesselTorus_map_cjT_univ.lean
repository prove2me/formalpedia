-- Prove2me | Theorems.hex_b3.hex_97.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_map_cjT_univ
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.map_cjT_univ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:03.086399+00:00
-- url     : https://prove2.me/theorems/b397e1ce-ef63-52e8-b504-f68efaeb5a2d
-- title:
--   Frame Bound From Bessel Torus: map cj T univ
-- statement:
--   The Frame Bound From Bessel Torus construction uses the map cj T univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L63-L64

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.map_cjT_univ (μ : Measure (Mt k r)) : (μ.map (cjT k r κ τ)) Set.univ = μ Set.univ := by sorry
