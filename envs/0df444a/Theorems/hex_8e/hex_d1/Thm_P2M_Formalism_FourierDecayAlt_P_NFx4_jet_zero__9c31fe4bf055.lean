-- Prove2me | Theorems.hex_8e.hex_d1.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_jet_zero__9c31fe4bf055
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_jet_zero__9c31fe4bf055
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:55.316267+00:00
-- url     : https://prove2.me/theorems/8ed15670-b6fe-571c-bac2-04c106e8888b
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 jet zero  9c31fe4bf055: P2 M Formalism Fourier Decay Alt P NFx4 jet zero  9c31fe4bf055
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 jet zero  9c31fe4bf055 construction uses the P2 M Formalism Fourier Decay Alt P NFx4 jet zero  9c31fe4bf055 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L376-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L376-L377

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_jet_zero__9c31fe4bf055 : JetT (E := E) U ζ0 (fun _ => 0) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«jet_zero'» := P2M_Formalism_FourierDecayAlt_P_NFx4_jet_zero__9c31fe4bf055
