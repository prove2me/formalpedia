-- Prove2me | Theorems.hex_d6.hex_ff.Thm_GlobalTheory_IntFormsRank_span_inf_eq
-- name    : GlobalTheory.IntFormsRank.span_inf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:14:50.564648+00:00
-- url     : https://prove2.me/theorems/d6ffb19f-746d-53b5-ad8f-a39324b24efe
-- title:
--   Int Forms Rank: span inf eq
-- statement:
--   The Int Forms Rank construction uses the span inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFormsSpanInvariant.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFormsSpanInvariant.lean#L23-L42

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_be.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroSmulMemSpan
import Definitions.hex_77.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormsSpanInvariant
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e1.hex_c5.Thm_Formalism_LatticeBaseChangeAlt_LatticeDescentAlt_span_inf_eq
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IntFormsRank
variable {LL : Type} [Field LL] [NumberField LL] {n : ℕ}

theorem GlobalTheory.IntFormsRank.span_inf_eq (T : Set (Fin n → LL)) (hT : Submodule.span LL T = ⊤) (S : Submodule LL (Fin n → LL)) :
    Submodule.span LL ((Submodule.span (𝓞 LL) T ⊓ S.restrictScalars (𝓞 LL) : Submodule (𝓞 LL) (Fin n → LL)) :
      Set (Fin n → LL)) = S := by sorry
