-- Prove2me | Theorems.hex_bf.hex_b4.Thm_Formalism_FourierDecayAlt_P_GaugeNormPower_hasDerivAt_prodPow
-- name    : Formalism.FourierDecayAlt.P.GaugeNormPower.hasDerivAt_prodPow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:50.169365+00:00
-- url     : https://prove2.me/theorems/bfb45e8b-f0c1-51b6-9114-4f4e42c4df2e
-- title:
--   Gauge Norm Power: has Deriv At prod Pow
-- statement:
--   The Gauge Norm Power construction uses the has Deriv At prod Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtNormPow.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtNormPow.lean#L37-L54

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GaugeNormPower
open Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.GaugeNormPower.hasDerivAt_prodPow (r : ℕ) (n : Fin r → ℕ) (c : Fin r → ℂ) (hc : c ∈ OmX r) (l : Fin r) (v : ℂ) :
    HasDerivAt (fun t : ℝ => ∏ a, ‖(c + t • (Pi.single l v : Fin r → ℂ)) a‖ ^ n a)
      ((n l : ℝ) * (∏ a, ‖c a‖ ^ n a) * ((v * conj (c l)).re / ‖c l‖ ^ 2)) 0 := by sorry
