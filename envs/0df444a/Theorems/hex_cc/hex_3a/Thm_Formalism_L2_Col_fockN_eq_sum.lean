-- Prove2me | Theorems.hex_cc.hex_3a.Thm_Formalism_L2_Col_fockN_eq_sum
-- name    : Formalism.L2.Col.fockN_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:01:34.288152+00:00
-- url     : https://prove2.me/theorems/cc3a4b79-a9a8-54a8-afc6-685b6fcc0f1f
-- title:
--   Col: fock N eq sum
-- statement:
--   The Col construction uses the fock N eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L26-L31

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {σ : Type}

theorem Formalism.L2.Col.fockN_eq_sum (f : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : f.support ⊆ S) :
    fockN f = ∑ m ∈ S, ‖coeff m f‖ ^ 2 * (mfact m : ℝ) := by sorry
