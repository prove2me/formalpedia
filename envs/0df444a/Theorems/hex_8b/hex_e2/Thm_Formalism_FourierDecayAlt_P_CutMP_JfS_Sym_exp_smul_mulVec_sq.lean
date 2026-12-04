-- Prove2me | Theorems.hex_8b.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_exp_smul_mulVec_sq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.exp_smul_mulVec_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:31.798792+00:00
-- url     : https://prove2.me/theorems/8be28b08-6276-5705-9bf6-de6bd5bfd076
-- title:
--   Sym: exp smul mul Vec sq
-- statement:
--   The Sym construction uses the exp smul mul Vec sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L39-L43

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.exp_smul_mulVec_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) (h : X *ᵥ (X *ᵥ y) = 0)
    (c : ℂ) : NormedSpace.exp (c • X) *ᵥ y = y + c • (X *ᵥ y) := by sorry
