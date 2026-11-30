-- Prove2me | Theorems.hex_8c.hex_51.Thm_Formalism_FourierDecayAlt_P_PBM_rnAct_rnAct_inv
-- name    : Formalism.FourierDecayAlt.P.PBM.rnAct_rnAct_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:17:52.492966+00:00
-- url     : https://prove2.me/theorems/8c514ac2-19ad-5a02-9f1f-8fa6f1385f7b
-- title:
--   PBM: rn Act rn Act inv
-- statement:
--   The PBM construction uses the rn Act rn Act inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurePreservingProdPermThree.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurePreservingProdPermThree.lean#L120-L122

import Definitions.hex_20.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UTransEMp
import Definitions.hex_7d.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdPermThree
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ} (σ : Equiv.Perm (Fin r)) (y1 y1' : B.Mat k 0)
  (A : (C2.Lstidx σ.symm → ℂ) → Matrix (Fin r) (Fin r) ℂ) (hA : ∀ x, A x ∈ C2.UTset r)
  (hAc : ∀ i j, Measurable fun x => A x i j) (hAi : ∀ i j, Measurable fun x => (A x)⁻¹ i j)

theorem Formalism.FourierDecayAlt.P.PBM.rnAct_rnAct_inv {a : B.Mat k 0} (ha : IsUnit a.det) (x : U.RC k r 0) : rnAct a (rnAct a⁻¹ x) = x := by sorry
