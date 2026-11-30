-- Prove2me | Theorems.hex_98.hex_3a.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ptMat_ptTr
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.ptMat_ptTr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:27:27.287584+00:00
-- url     : https://prove2.me/theorems/983a17c9-fa87-56b9-bffd-66b11a2b7890
-- title:
--   Frame Bound From Bessel Torus: pt Mat pt Tr
-- statement:
--   The Frame Bound From Bessel Torus construction uses the pt Mat pt Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L65-L69

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.ptMat_ptTr (hκ : 0 < κ) (hτ : 0 < τ) (γ : Point ℂ (r + 1)) (a b : Fin (r + 1)) :
    ptMat (ptTr κ τ hκ hτ γ) a b = ((tF r κ τ a * tF r κ τ b : ℝ) : ℂ) * ptMat γ a b := by sorry
