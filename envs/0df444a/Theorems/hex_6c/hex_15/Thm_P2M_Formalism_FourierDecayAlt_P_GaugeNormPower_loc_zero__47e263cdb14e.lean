-- Prove2me | Theorems.hex_6c.hex_15.Thm_P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_zero__47e263cdb14e
-- name    : P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_zero__47e263cdb14e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:56.149033+00:00
-- url     : https://prove2.me/theorems/6c1523cf-4655-5de3-b9f2-fb6613fc1dd1
-- title:
--   P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc zero  47e263cdb14e: P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc zero  47e263cdb14e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc zero  47e263cdb14e construction uses the P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc zero  47e263cdb14e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RaisingCompactSupport.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RaisingCompactSupport.lean#L45-L46

import Definitions.hex_34.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadAATopOfParts
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContDiffHerm
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GaugeNormPower
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_zero__47e263cdb14e {m : ℕ∞} {g : Mat k r} : Loc m (fun _ => (0 : E)) g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«GaugeNormPower».«loc_zero'» := P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_zero__47e263cdb14e
