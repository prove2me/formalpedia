-- Prove2me | Theorems.hex_5c.hex_ba.Thm_QEC_Coding_CSSGibbs_gibbs_rectangle_trace
-- name    : QEC.Coding.CSSGibbs.gibbs_rectangle_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:45:23.639837+00:00
-- url     : https://prove2.me/theorems/5cbac765-f1fb-463d-b950-2c6c2bd97296
-- title:
--   CSSGibbs: gibbs rectangle trace
-- statement:
--   The CSSGibbs construction uses the gibbs rectangle trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L123-L132
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L123-L132

import Definitions.hex_d0.hex_06.Def_QEC_Coding_CSS_GibbsSyndrome_Gibbs
import Definitions.hex_ec.hex_8c.Def_QEC_Coding_CSS_GibbsSyndrome_Selection
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical Semantics
open scoped BigOperators
variable {ι κP κQ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_807a85e857_19
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_807a85e857_20

theorem QEC.Coding.CSSGibbs.gibbs_rectangle_trace (β : ℝ)
    (A : Finset (LinearMap.range P)) (B : Finset (LinearMap.range Q)) :
    LinearMap.trace ℂ (Qubit.QubitRegister ι)
      ((gibbs P Q β).toOperator * selectedProjector P Q horth (A ×ˢ B)) =
      (((∑ a ∈ A, rowProbability P (2*β) a) *
        (∑ b ∈ B, rowProbability Q (2*β) b) : ℝ) : ℂ) := by sorry
