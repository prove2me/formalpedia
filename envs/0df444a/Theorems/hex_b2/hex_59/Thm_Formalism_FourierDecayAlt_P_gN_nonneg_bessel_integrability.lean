-- Prove2me | Theorems.hex_b2.hex_59.Thm_Formalism_FourierDecayAlt_P_gN_nonneg_bessel_integrability
-- name    : Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:18:02.803554+00:00
-- url     : https://prove2.me/theorems/b2590e1f-d194-5b1f-8634-82703dc7a660
-- title:
--   P: g N nonneg bessel integrability
-- statement:
--   The P construction uses the g N nonneg bessel integrability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/IntegrableGNRpowOfLintegralLtTop.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/IntegrableGNRpowOfLintegralLtTop.lean#L14-L14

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

theorem Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability {k r : ℕ} (x : Formalism.FourierDecayAlt.B.Mat k r) : 0 ≤ Formalism.FourierDecayAlt.B.gN x := by sorry
