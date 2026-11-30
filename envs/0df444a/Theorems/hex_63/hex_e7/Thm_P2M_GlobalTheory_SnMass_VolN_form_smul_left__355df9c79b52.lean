-- Prove2me | Theorems.hex_63.hex_e7.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52
-- name    : P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:32:37.381886+00:00
-- url     : https://prove2.me/theorems/63e77ba1-9f99-4ef3-b0c1-de42e18c9f09
-- title:
--   P2 M Global Theory Sn Mass Vol N form smul left  355df9c79b52: P2 M Global Theory Sn Mass Vol N form smul left  355df9c79b52
-- statement:
--   The P2 M Global Theory Sn Mass Vol N form smul left  355df9c79b52 construction uses the P2 M Global Theory Sn Mass Vol N form smul left  355df9c79b52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L20-L23

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52 (c : E) (x y : Fin n → E) :
    _root_.GlobalTheory.SgAlg.form σ J (c • x) y = c * _root_.GlobalTheory.SgAlg.form σ J x y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«form_smul_left'» := P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52
