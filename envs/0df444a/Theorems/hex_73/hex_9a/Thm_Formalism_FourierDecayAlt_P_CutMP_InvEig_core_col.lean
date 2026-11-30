-- Prove2me | Theorems.hex_73.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_core_col
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.core_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:00:25.072751+00:00
-- url     : https://prove2.me/theorems/739acb88-a495-5543-854a-45bb6af82c04
-- title:
--   Inv Eig: core col
-- statement:
--   The Inv Eig construction uses the core col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L14-L26

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.core_col {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (η : Fin (N + 1) → ℂ) (h : T *ᵥ η = η)
    (j : Fin (N + 1)) :
    ∑ p, η p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix p.succAbove j.succAbove).det) =
      (-1 : ℂ) ^ (j : ℕ) * (T.det * η j) := by sorry
