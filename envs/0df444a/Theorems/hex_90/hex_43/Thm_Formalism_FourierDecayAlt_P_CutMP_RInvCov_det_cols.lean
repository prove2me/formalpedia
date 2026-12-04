-- Prove2me | Theorems.hex_90.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCov_det_cols
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCov.det_cols
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:22:59.182982+00:00
-- url     : https://prove2.me/theorems/90436b19-77d6-53dd-81b7-dc263692fdca
-- title:
--   RInv Cov: det cols
-- statement:
--   The RInv Cov construction uses the det cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCov.lean#L174-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCov.lean#L174-L177

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_05.hex_bb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumLocalExpansion
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Definitions.hex_fb.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.RInvCov
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.LieDecompositionLocal Formalism.FourierDecayAlt.P.FourTermExpansion
  Formalism.FourierDecayAlt.P.FiniteSumLocalExpansion
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCov.det_cols {t N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (b d : Fin t → Fin N) :
    ∑ σ : Equiv.Perm (Fin t), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, S (b j) ((d ∘ σ) j) = (S.submatrix b d).det := by sorry
