-- Prove2me | Theorems.hex_b3.hex_99.Thm_Formalism_FourierDecayAlt_P_PBL_ofFn_split
-- name    : Formalism.FourierDecayAlt.P.PBL.ofFn_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:53:43.809328+00:00
-- url     : https://prove2.me/theorems/b3997798-ef4a-5192-99c1-f63256c707f8
-- title:
--   PBL: of Fn split
-- statement:
--   The PBL construction uses the of Fn split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OfFnSplit.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OfFnSplit.lean#L35-L58

import Definitions.hex_2e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectPlusWordLe
import Definitions.hex_26.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OfFnSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBL.ofFn_split {K : ℕ} (f : Fin K → ℝ) (ys₁ : List ℝ) (y : ℝ) (ys₂ : List ℝ)
    (h : List.ofFn f = ys₁ ++ y :: ys₂) :
    ∃ b₀ : Fin K, b₀.val = ys₁.length ∧ y = f b₀ ∧ ys₁.length + 1 + ys₂.length = K ∧
      ∀ y' ∈ ys₂, ∃ b' : Fin K, b₀ < b' ∧ y' = f b' := by sorry
