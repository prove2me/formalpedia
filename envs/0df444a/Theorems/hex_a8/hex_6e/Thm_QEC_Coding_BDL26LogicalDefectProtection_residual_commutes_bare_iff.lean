-- Prove2me | Theorems.hex_a8.hex_6e.Thm_QEC_Coding_BDL26LogicalDefectProtection_residual_commutes_bare_iff
-- name    : QEC.Coding.BDL26LogicalDefectProtection.residual_commutes_bare_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T19:44:54.538882+00:00
-- url     : https://prove2.me/theorems/a86eb994-d368-47ec-ae35-3222cc09609d
-- title:
--   BDL26 Logical Defect Protection: residual commutes bare iff
-- statement:
--   The BDL26 Logical Defect Protection construction uses the residual commutes bare iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDefectProtection.lean#L154-L166
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDefectProtection.lean#L154-L166

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_17.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundedRateDavies
import Definitions.hex_ae.hex_7a.Def_QEC_Coding_Core_Duality
import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectProtection
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_23
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_24

theorem QEC.Coding.BDL26LogicalDefectProtection.residual_commutes_bare_iff (s : Visible S n) (E : Binary (Physical S (n+2))) :
    (Commutes (residual S n s E) (BDL26BareLogicalPair.logicalX S (n+2)) ∧
      Commutes (residual S n s E) (BDL26BareLogicalPair.logicalZ S (n+2))) ↔
      dX S n s E = 0 ∧ dZ S n s E = 0 := by sorry
