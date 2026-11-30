-- Prove2me | Theorems.hex_ca.hex_02.Thm_QEC_Coding_CSSGibbs_selectedProjector_mul
-- name    : QEC.Coding.CSSGibbs.selectedProjector_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:44:52.208342+00:00
-- url     : https://prove2.me/theorems/ca02c31f-a467-4871-acc0-3dabf15237f3
-- title:
--   CSSGibbs: selected Projector mul
-- statement:
--   The CSSGibbs construction uses the selected Projector mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L58-L65
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L58-L65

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

theorem QEC.Coding.CSSGibbs.selectedProjector_mul (A B : Finset (Realizable P Q)) :
    selectedProjector P Q horth A * selectedProjector P Q horth B =
      selectedProjector P Q horth (A ∩ B) := by sorry
