-- Prove2me | Theorems.hex_ca.hex_19.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_nL_eq
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.nL_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:40.921096+00:00
-- url     : https://prove2.me/theorems/ca19d4a4-de5e-53a5-bd78-a01e713a3157
-- title:
--   Single Entry Hermitian Products: n L eq
-- statement:
--   The Single Entry Hermitian Products construction uses the n L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L68-L68

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable (j : ℕ) (hj : j + 1 ≤ r) (a : Fin j → ℂ)

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.nL_eq : LevelPointCoordinates.nL k r j hj a = 1 + Xn j hj a := by sorry
