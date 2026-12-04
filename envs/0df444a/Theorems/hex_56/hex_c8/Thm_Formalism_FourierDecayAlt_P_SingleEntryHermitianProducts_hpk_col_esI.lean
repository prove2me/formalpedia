-- Prove2me | Theorems.hex_56.hex_c8.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hpk_col_esI
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hpk_col_esI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:12.3907+00:00
-- url     : https://prove2.me/theorems/56c85bb8-39a3-52cd-a28d-16b11ce822cc
-- title:
--   Single Entry Hermitian Products: hpk col es I
-- statement:
--   The Single Entry Hermitian Products construction uses the hpk col es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L25-L29

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Theorems.hex_6a.hex_4a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_hpk_col_esI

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

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hpk_col_esI (i : Fin (2 * r + k + 1)) (c : Fin r) :
    Hpk k r i (esI k r c) = if i = eI k r c then 1 else 0 := by sorry
