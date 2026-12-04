-- Prove2me | Theorems.hex_9e.hex_2d.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hXHX
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hXHX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:14:54.682347+00:00
-- url     : https://prove2.me/theorems/9e2dad25-6da9-5a4a-97dc-ff956177b92e
-- title:
--   Single Entry Hermitian Products: h XHX
-- statement:
--   The Single Entry Hermitian Products construction uses the h XHX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L95-L106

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

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hXHX : (Xn (k := k) j hj a)ᴴ * Hpk k r * Xn j hj a = 0 := by sorry
