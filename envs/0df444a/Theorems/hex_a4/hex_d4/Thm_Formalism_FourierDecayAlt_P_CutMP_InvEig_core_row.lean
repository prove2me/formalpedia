-- Prove2me | Theorems.hex_a4.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_core_row
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.core_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:01:54.775115+00:00
-- url     : https://prove2.me/theorems/a4d4f331-f98d-5094-9ccf-79b83b918915
-- title:
--   Inv Eig: core row
-- statement:
--   The Inv Eig construction uses the core row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L28-L37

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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.core_row {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (η : Fin (N + 1) → ℂ) (h : η ᵥ* T = η)
    (j : Fin (N + 1)) :
    ∑ p, η p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix j.succAbove p.succAbove).det) =
      (-1 : ℂ) ^ (j : ℕ) * (T.det * η j) := by sorry
