-- Prove2me | Theorems.hex_b3.hex_da.Thm_Formalism_FourierDecayAlt_P_CutBP_deg_le
-- name    : Formalism.FourierDecayAlt.P.CutBP.deg_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:59:48.878453+00:00
-- url     : https://prove2.me/theorems/b3da063e-f2aa-5e10-9e9b-7fa137699b95
-- title:
--   Cut BP: deg le
-- statement:
--   The Cut BP construction uses the deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFOpOKMulGPf.lean#L162-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFOpOKMulGPf.lean#L162-L182

import Definitions.hex_b1.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulG
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.BetaSesquilinearity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.deg_le (C : ℝ) (P : M.Par) (N : ℕ) :
    (((2 * P.r + 2) * N : ℕ) : ℝ) + C * ((P.r : ℝ) + 1) * CutMP.nDim P.k P.r * ((N : ℝ) + 1) ≤
      (max C 0 + 2) * ((P.r : ℝ) + 1) * CutMP.nDim P.k P.r * ((N : ℝ) + 1) := by sorry
