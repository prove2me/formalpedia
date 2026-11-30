-- Prove2me | Theorems.hex_be.hex_f2.Thm_QEC_Coding_BDL26PairedDecoderPhase_coupling_protected_selected
-- name    : QEC.Coding.BDL26PairedDecoderPhase.coupling_protected_selected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T17:58:25.538487+00:00
-- url     : https://prove2.me/theorems/bef23e6f-2038-4c14-a250-1be085cdd39b
-- title:
--   BDL26 Paired Decoder Phase: coupling protected selected
-- statement:
--   The BDL26 Paired Decoder Phase construction uses the coupling protected selected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L358-L368
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L358-L368

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderPhase
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_27
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_28

theorem QEC.Coding.BDL26PairedDecoderPhase.coupling_protected_selected (A : Finset (Visible S n)) (q : Physical S (n + 2))
    (axis : CSSDaviesLocality.Axis) (logical : Binary (Physical S (n + 2)))
    (hlogical : (code S n).InBinaryNormalizer logical)
    (hx : ∀ s ∈ A, ∃ a, wordLinearMapTranspose (xSyndrome S (n + 2)) a =
      (residual S n s (CSSDaviesLocality.singlePauli q axis)).vector.xPart)
    (hz : ∀ s ∈ A, ∃ b, wordLinearMapTranspose (zSyndrome S (n + 2)) b =
      (residual S n s (CSSDaviesLocality.singlePauli q axis)).vector.zPart) :
    (BDL26CSSDaviesLocality.coupling S (n + 2) q axis * dressed S n logical -
      dressed S n logical * BDL26CSSDaviesLocality.coupling S (n + 2) q axis) *
        BDL26TwoSectorBadProjector.selected S (n + 2) A = 0 := by sorry
