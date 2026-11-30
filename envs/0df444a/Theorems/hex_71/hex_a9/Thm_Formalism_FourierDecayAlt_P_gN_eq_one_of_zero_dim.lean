-- Prove2me | Theorems.hex_71.hex_a9.Thm_Formalism_FourierDecayAlt_P_gN_eq_one_of_zero_dim
-- name    : Formalism.FourierDecayAlt.P.gN_eq_one_of_zero_dim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:34.251299+00:00
-- url     : https://prove2.me/theorems/71a9f747-1fc0-5b7d-b754-23bdb3428215
-- title:
--   P: g N eq one of zero dim
-- statement:
--   The P construction uses the g N eq one of zero dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/IntegrableGNRpowOfLintegralLtTop.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/IntegrableGNRpowOfLintegralLtTop.lean#L16-L23

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.gN_eq_one_of_zero_dim (x : Formalism.FourierDecayAlt.B.Mat 0 0) (hx : x ∈ UH (Hpk 0 0)) : Formalism.FourierDecayAlt.B.gN x = 1 := by sorry
