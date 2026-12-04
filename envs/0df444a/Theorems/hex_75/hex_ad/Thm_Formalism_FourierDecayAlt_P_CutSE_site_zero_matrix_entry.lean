-- Prove2me | Theorems.hex_75.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutSE_site_zero_matrix_entry
-- name    : Formalism.FourierDecayAlt.P.CutSE.site_zero_matrix_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:02:42.297487+00:00
-- url     : https://prove2.me/theorems/75ad9965-faa3-5a38-b56d-7364cc97664c
-- title:
--   Cut SE: site zero matrix entry
-- statement:
--   The Cut SE construction uses the site zero matrix entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L74-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L74-L93

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutSE.site_zero_matrix_entry (L : R.LevelData A r) (l : Fin r) (s Y : ℂ) (f : A) (hci : Commute f (L.ci l))
    (hp : L.p l * f = f * L.p l + algebraMap ℂ A s * f * L.c l) :
    (((L.Tl (Y + 1) l)ᵀ * (Matrix.diagonal (fun _ => f) * Jm) * L.Tl Y l : Matrix (Fin 2) (Fin 2) A) 0 0) =
      algebraMap ℂ A s * f := by sorry
