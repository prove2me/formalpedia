-- Prove2me | Theorems.hex_bf.hex_07.Thm_P2M_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_pi__le_one_6175be1198bc
-- name    : P2M_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_pi__le_one_6175be1198bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:39.005132+00:00
-- url     : https://prove2.me/theorems/bf076a65-58ec-513c-bf22-ac6572169bab
-- title:
--   P2 M Formalism Fourier Decay Alt P Smooth Extension Closed Set norm pi  le one 6175be1198bc: P2 M Formalism Fourier Decay Alt P Smooth Extension Closed Set norm pi  le one 6175be1198bc
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Smooth Extension Closed Set norm pi  le one 6175be1198bc construction uses the P2 M Formalism Fourier Decay Alt P Smooth Extension Closed Set norm pi  le one 6175be1198bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L162-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L162-L163

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_pi__le_one_6175be1198bc (Bs : B.RealPlaceData k r Wp Wq) {h : B.Mat k r} (hh : h ∈ UWset k r Bs.z') : ‖Bs.π' h‖ ≤ 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«SmoothExtensionClosedSet».«norm_pi'_le_one» := P2M_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_pi__le_one_6175be1198bc
