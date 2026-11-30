-- Prove2me | Theorems.hex_8a.hex_5f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_permutationMatrix_mul_apply
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.permutationMatrix_mul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:16:23.422211+00:00
-- url     : https://prove2.me/theorems/8a5f6c36-da61-5802-a55b-99bc34daf3d1
-- title:
--   UC: permutation Matrix mul apply
-- statement:
--   The UC construction uses the permutation Matrix mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L303-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L303-L304

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_9d.hex_fd.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_mul_apply
import Theorems.hex_c4.hex_8b.Thm_Formalism_FourierDecayAlt_P_Ux5_permutationMatrix_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.permutationMatrix_mul_apply (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : (U.wP σ * M) i j = M (σ i) j := by sorry
