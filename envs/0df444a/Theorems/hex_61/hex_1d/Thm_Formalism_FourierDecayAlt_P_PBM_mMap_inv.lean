-- Prove2me | Theorems.hex_61.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBM_mMap_inv
-- name    : Formalism.FourierDecayAlt.P.PBM.mMap_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:49:16.481747+00:00
-- url     : https://prove2.me/theorems/611d554d-bbf3-5aa0-8841-22587c54568e
-- title:
--   PBM: m Map inv
-- statement:
--   The PBM construction uses the m Map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L100-L113

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.mMap_inv {ρ : ℕ} (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k ρ) (hZ : IsUnit Z.det) (hγ : IsUnit γ.det) :
    (mMap k j ρ Z γ)⁻¹ = mMap k j ρ Zᴴ γ⁻¹ := by sorry
