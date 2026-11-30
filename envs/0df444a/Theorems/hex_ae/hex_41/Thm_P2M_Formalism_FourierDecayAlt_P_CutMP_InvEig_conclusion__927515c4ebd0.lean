-- Prove2me | Theorems.hex_ae.hex_41.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_conclusion__927515c4ebd0
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_conclusion__927515c4ebd0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:20.942681+00:00
-- url     : https://prove2.me/theorems/ae41ff9b-9e36-50d5-b522-74440665bd09
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig conclusion  927515c4ebd0: P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig conclusion  927515c4ebd0
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig conclusion  927515c4ebd0 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Inv Eig conclusion  927515c4ebd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L319-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L319-L402

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_conclusion__927515c4ebd0 {z' : Fin (2 * r + k + 1) → ℂ} (hz' : inWb k r z') (P : B.Mat k r)
    (hPV0 : ∀ i j : Fin (2 * r + k + 1), r + k < i.val → j.val ≤ r + k → P i j = 0)
    (hdet : P.det = (P.submatrix (e0 k r) (e0 k r)).det)
    (hζ : (fun p => herm (Hpk k r) (bvec (e0 k r p)) z') ᵥ* (P.submatrix (e0 k r) (e0 k r)) =
      (fun p => herm (Hpk k r) (bvec (e0 k r p)) z'))
    (c : Fin (r + k) → Fin (2 * r + k + 1)) (hc : StrictMono c) :
    ∑ i, alP k r z' i * (P.submatrix c (rowsR k r i)).det =
      P.det * ∑ i, alP k r z' i * (if c = rowsR k r i then 1 else 0) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«InvEig».«conclusion₃» := P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_conclusion__927515c4ebd0
