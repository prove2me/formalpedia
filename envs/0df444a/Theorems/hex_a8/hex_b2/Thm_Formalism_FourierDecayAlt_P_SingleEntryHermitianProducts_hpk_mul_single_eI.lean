-- Prove2me | Theorems.hex_a8.hex_b2.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hpk_mul_single_eI
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hpk_mul_single_eI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:13:09.167085+00:00
-- url     : https://prove2.me/theorems/a8b2239d-6035-51ff-be02-249245292512
-- title:
--   Single Entry Hermitian Products: hpk mul single e I
-- statement:
--   The Single Entry Hermitian Products construction uses the hpk mul single e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L31-L38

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

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hpk_mul_single_eI (c : Fin r) (q : Fin (2 * r + k + 1)) (x : ℂ) :
    Hpk k r * Matrix.single (eI k r c) q x = Matrix.single (esI k r c) q x := by sorry
