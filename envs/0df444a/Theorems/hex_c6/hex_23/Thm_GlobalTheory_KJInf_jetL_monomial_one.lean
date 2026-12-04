-- Prove2me | Theorems.hex_c6.hex_23.Thm_GlobalTheory_KJInf_jetL_monomial_one
-- name    : GlobalTheory.KJInf.jetL_monomial_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:30.55887+00:00
-- url     : https://prove2.me/theorems/c623bf69-ec9e-5014-9608-aeabc8e36875
-- title:
--   KJInf: jet L monomial one
-- statement:
--   The KJInf construction uses the jet L monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L84-L88

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.KJInf.jetL_monomial_one (c : ι → ℂ) (G : VCx ι a b → ℂ) (m : (ι × Fin b × Fin a) →₀ ℕ) :
    jetL c G (monomial m (1 : ℂ)) = jetC c G m := by sorry
