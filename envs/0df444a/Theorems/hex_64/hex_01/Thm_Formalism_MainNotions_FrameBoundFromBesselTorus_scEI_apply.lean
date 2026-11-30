-- Prove2me | Theorems.hex_64.hex_01.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_scEI_apply
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:50.639811+00:00
-- url     : https://prove2.me/theorems/64012c87-fc48-5206-a2fe-cbcc0a92e4d6
-- title:
--   Frame Bound From Bessel Torus: sc EI apply
-- statement:
--   The Frame Bound From Bessel Torus construction uses the sc EI apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L130-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L130-L130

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_apply (y : EuclideanSpace ℝ (IxE k r)) (p : IxE k r) : scEI k r κ τ y p = scFI k r κ τ p * y p := by sorry
