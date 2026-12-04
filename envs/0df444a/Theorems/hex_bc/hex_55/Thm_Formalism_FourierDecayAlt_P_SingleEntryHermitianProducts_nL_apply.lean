-- Prove2me | Theorems.hex_bc.hex_55.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_nL_apply
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.nL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:47.662162+00:00
-- url     : https://prove2.me/theorems/bc55c5be-7029-5c46-93a3-adc02f16d91b
-- title:
--   Single Entry Hermitian Products: n L apply
-- statement:
--   The Single Entry Hermitian Products construction uses the n L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L119-L124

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

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.nL_apply (p q : Fin (2 * r + k + 1)) :
    LevelPointCoordinates.nL k r j hj a p q = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) p q +
      ∑ b : Fin j, (a b * Matrix.single (esI k r ⟨j, by omega⟩) (esI k r ⟨b, by omega⟩) (1 : ℂ) p q -
        conj (a b) * Matrix.single (eI k r ⟨b, by omega⟩) (eI k r ⟨j, by omega⟩) (1 : ℂ) p q) := by sorry
