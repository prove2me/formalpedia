-- Prove2me | Theorems.hex_5b.hex_db.Thm_P2M_GlobalTheory_SnMass_VolN_form_sum_left__ea33744c770a
-- name    : P2M_GlobalTheory_SnMass_VolN_form_sum_left__ea33744c770a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:34:04.148343+00:00
-- url     : https://prove2.me/theorems/5bdbc2ee-f181-4f6d-9791-8b39ea1c6aba
-- title:
--   P2 M Global Theory Sn Mass Vol N form sum left  ea33744c770a: P2 M Global Theory Sn Mass Vol N form sum left  ea33744c770a
-- statement:
--   The P2 M Global Theory Sn Mass Vol N form sum left  ea33744c770a construction uses the P2 M Global Theory Sn Mass Vol N form sum left  ea33744c770a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L45-L53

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

theorem P2M_GlobalTheory_SnMass_VolN_form_sum_left__ea33744c770a {ι : Type} (S : Finset ι) (g : ι → Fin n → E)
    (y : Fin n → E) :
    _root_.GlobalTheory.SgAlg.form σ J (∑ c ∈ S, g c) y = ∑ c ∈ S, _root_.GlobalTheory.SgAlg.form σ J (g c) y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«form_sum_left'» := P2M_GlobalTheory_SnMass_VolN_form_sum_left__ea33744c770a
