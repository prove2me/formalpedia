-- Prove2me | Theorems.hex_96.hex_7d.Thm_QEC_Coding_CSSGibbs_pauli_mul_projector_add
-- name    : QEC.Coding.CSSGibbs.pauli_mul_projector_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:32:27.30954+00:00
-- url     : https://prove2.me/theorems/967db306-c03d-4814-a65a-0173ca88b041
-- title:
--   CSSGibbs: pauli mul projector add
-- statement:
--   The CSSGibbs construction uses the pauli mul projector add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Translation.lean#L36-L44
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Translation.lean#L36-L44

import Definitions.hex_ec.hex_8c.Def_QEC_Coding_CSS_GibbsSyndrome_Selection
import Definitions.hex_c7.hex_97.Def_QEC_Coding_CSS_GibbsSyndrome_Translation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical PauliSymplectic StabilizerCode Semantics
open scoped BigOperators
variable {ι κP κQ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_22196e9987_17
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_22196e9987_18

theorem QEC.Coding.CSSGibbs.pauli_mul_projector_add (E : Binary ι) (s : Word (ZMod 2) (Sum κP κQ)) :
    toHermitianQubitOperator E * projector P Q horth s =
      projector P Q horth
        (s + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) E) *
      toHermitianQubitOperator E := by sorry
