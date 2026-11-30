-- Prove2me | Theorems.hex_4f.hex_6a.Thm_QEC_Coding_CSSGibbs_selectedProjector_total
-- name    : QEC.Coding.CSSGibbs.selectedProjector_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:29:38.825484+00:00
-- url     : https://prove2.me/theorems/4f6a58c1-5fd3-434e-bbe2-a8e2890a9c53
-- title:
--   CSSGibbs: selected Projector total
-- statement:
--   The CSSGibbs construction uses the selected Projector total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L74-L83
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L74-L83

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

theorem QEC.Coding.CSSGibbs.selectedProjector_total : selectedProjector P Q horth Finset.univ = 1 := by sorry
