-- Prove2me | Theorems.hex_ba.hex_1b.Thm_P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_add__4e2a56ac862d
-- name    : P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_add__4e2a56ac862d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:56.196228+00:00
-- url     : https://prove2.me/theorems/ba1bb954-dc44-5421-a206-5fe8f6af1e5c
-- title:
--   P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc add  4e2a56ac862d: P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc add  4e2a56ac862d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc add  4e2a56ac862d construction uses the P2 M Formalism Fourier Decay Alt P Gauge Norm Power loc add  4e2a56ac862d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RaisingCompactSupport.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RaisingCompactSupport.lean#L29-L35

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

theorem P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_add__4e2a56ac862d {m : ℕ∞} {f₁ f₂ : Mat k r → E} {g : Mat k r} (h₁ : Loc m f₁ g) (h₂ : Loc m f₂ g) :
    Loc m (fun x => f₁ x + f₂ x) g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«GaugeNormPower».«loc_add'» := P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_add__4e2a56ac862d
