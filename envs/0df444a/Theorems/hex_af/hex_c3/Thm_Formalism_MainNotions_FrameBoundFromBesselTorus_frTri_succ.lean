-- Prove2me | Theorems.hex_af.hex_c3.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_frTri_succ
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.frTri_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:45.027207+00:00
-- url     : https://prove2.me/theorems/afc327f7-6d5f-5334-a5f1-4bcd31b5afcc
-- title:
--   Frame Bound From Bessel Torus: fr Tri succ
-- statement:
--   The Frame Bound From Bessel Torus construction uses the fr Tri succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockExponentKappaIdentity.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockExponentKappaIdentity.lean#L119-L123

import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Definitions.hex_81.hex_5f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockExponentKappaIdentity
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.frTri_succ (d : ℕ) : frTri (d + 1) = frTri d + (d + 1) := by sorry
