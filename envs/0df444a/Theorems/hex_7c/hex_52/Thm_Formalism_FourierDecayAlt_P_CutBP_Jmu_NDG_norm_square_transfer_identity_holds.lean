-- Prove2me | Theorems.hex_7c.hex_52.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_norm_square_transfer_identity_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.norm_square_transfer_identity_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:21:14.138877+00:00
-- url     : https://prove2.me/theorems/7c52d7de-ebdc-561c-922d-093afaada5be
-- title:
--   NDG: norm square transfer identity holds
-- statement:
--   The NDG construction uses the norm square transfer identity holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSquareTransferIdentityHolds.lean#L55-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSquareTransferIdentityHolds.lean#L55-L77

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_5f.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSquareTransferIdentityHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.norm_square_transfer_identity_holds : NormSquareTransferIdentity := by sorry
