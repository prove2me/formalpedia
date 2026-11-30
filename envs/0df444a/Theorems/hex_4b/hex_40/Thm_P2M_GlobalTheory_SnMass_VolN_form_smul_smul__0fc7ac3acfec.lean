-- Prove2me | Theorems.hex_4b.hex_40.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_smul__0fc7ac3acfec
-- name    : P2M_GlobalTheory_SnMass_VolN_form_smul_smul__0fc7ac3acfec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:19.963439+00:00
-- url     : https://prove2.me/theorems/4b40b925-b197-5a92-829a-f49607c8645b
-- title:
--   P2 M Global Theory Sn Mass Vol N form smul smul  0fc7ac3acfec: P2 M Global Theory Sn Mass Vol N form smul smul  0fc7ac3acfec
-- statement:
--   The P2 M Global Theory Sn Mass Vol N form smul smul  0fc7ac3acfec construction uses the P2 M Global Theory Sn Mass Vol N form smul smul  0fc7ac3acfec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentCornerEntryMemIdealLattice.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentCornerEntryMemIdealLattice.lean#L17-L20

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCornerEntryMemIdealLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem P2M_GlobalTheory_SnMass_VolN_form_smul_smul__0fc7ac3acfec (σ : E →+* E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y : E) (u v : Fin n → E) :
    form σ J (y • u) (x • v) = σ x * y * form σ J u v := by sorry

alias «GlobalTheory».«SnMass».«VolN».«form_smul_smul'» := P2M_GlobalTheory_SnMass_VolN_form_smul_smul__0fc7ac3acfec
