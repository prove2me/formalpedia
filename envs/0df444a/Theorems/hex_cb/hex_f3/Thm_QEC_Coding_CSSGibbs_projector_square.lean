-- Prove2me | Theorems.hex_cb.hex_f3.Thm_QEC_Coding_CSSGibbs_projector_square
-- name    : QEC.Coding.CSSGibbs.projector_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:04:00.253456+00:00
-- url     : https://prove2.me/theorems/cbf35d9d-b0b0-4b24-a428-782eb88a4010
-- title:
--   CSSGibbs: projector square
-- statement:
--   The CSSGibbs construction uses the projector square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Projectors.lean#L214-L216
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Projectors.lean#L214-L216

import Definitions.hex_ba.hex_0d.Def_QEC_Coding_CSS_Syndrome
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_ec.hex_8f.Def_QEC_Coding_Stabilizer_BasisAction
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_58.hex_82.Def_QEC_Coding_CSS_GibbsSyndrome_Projectors
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical PauliSymplectic StabilizerCode Semantics
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {κP κQ : Type} [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

theorem QEC.Coding.CSSGibbs.projector_square (s : Word (ZMod 2) (Sum κP κQ)) :
    projector P Q horth s * projector P Q horth s = projector P Q horth s := by sorry
