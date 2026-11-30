-- Prove2me | Theorems.hex_57.hex_ae.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_vecD
-- name    : Formalism.FourierDecayAlt.P.DeterminantVectorSums.vecD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T17:30:54.883355+00:00
-- url     : https://prove2.me/theorems/57aeeca5-5ccc-4362-be1c-a6de505a2e7f
-- title:
--   Determinant Vector Sums: vec D
-- statement:
--   The Determinant Vector Sums construction uses the vec D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarSumLemmas.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarSumLemmas.lean#L68-L84

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DeterminantVectorSums
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A] {N : ℕ} (E : Fin (N + 1) → Fin (N + 1) → A)

theorem Formalism.FourierDecayAlt.P.DeterminantVectorSums.vecD (hE : GlRel E) (y : Fin (N + 1) → A) (hy : IsVec E y) : IsVec E (fun l => ∑ c, E c l * y c) := by sorry
