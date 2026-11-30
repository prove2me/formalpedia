-- Prove2me | Theorems.hex_a3.hex_af.Thm_P2M_GlobalTheory_SnMass_VolN_form_sub_left__b4031183586e
-- name    : P2M_GlobalTheory_SnMass_VolN_form_sub_left__b4031183586e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:20.178066+00:00
-- url     : https://prove2.me/theorems/a3af518b-5eac-49e2-959a-02947ef40ac2
-- title:
--   P2 M Global Theory Sn Mass Vol N form sub left  b4031183586e: P2 M Global Theory Sn Mass Vol N form sub left  b4031183586e
-- statement:
--   The P2 M Global Theory Sn Mass Vol N form sub left  b4031183586e construction uses the P2 M Global Theory Sn Mass Vol N form sub left  b4031183586e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L36-L40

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

theorem P2M_GlobalTheory_SnMass_VolN_form_sub_left__b4031183586e (x x' y : Fin n → E) :
    _root_.GlobalTheory.SgAlg.form σ J (x - x') y =
      _root_.GlobalTheory.SgAlg.form σ J x y - _root_.GlobalTheory.SgAlg.form σ J x' y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«form_sub_left'» := P2M_GlobalTheory_SnMass_VolN_form_sub_left__b4031183586e
