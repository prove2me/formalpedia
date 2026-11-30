-- Prove2me | Theorems.hex_7b.hex_e7.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_dens_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_int_dens_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:03.378838+00:00
-- url     : https://prove2.me/theorems/7be74cec-ed69-5f79-984d-80cb7ff0185d
-- title:
--   Levi Coordinates: cn int dens le
-- statement:
--   The Levi Coordinates construction uses the cn int dens le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L57-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L57-L70

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_int_dens_le {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (hf : 1 ≤ f) (hj : ∀ x, 1 ≤ j x) (hn : 1 ≤ n0) :
    ∫⁻ t in cn_Reg a, ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤ 1 := by sorry
