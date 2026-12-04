-- Prove2me | Theorems.hex_4e.hex_f1.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hpk_col_eI
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hpk_col_eI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:00.204787+00:00
-- url     : https://prove2.me/theorems/4ef1dd29-d093-5799-96d9-017d06515317
-- title:
--   Single Entry Hermitian Products: hpk col e I
-- statement:
--   The Single Entry Hermitian Products construction uses the hpk col e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L19-L23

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

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hpk_col_eI (i : Fin (2 * r + k + 1)) (c : Fin r) :
    Hpk k r i (eI k r c) = if i = esI k r c then 1 else 0 := by sorry
