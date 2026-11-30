-- Prove2me | Theorems.hex_a3.hex_fe.Thm_GlobalTheory_CongNIndex_exists_finset
-- name    : GlobalTheory.CongNIndex.exists_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:16:53.245812+00:00
-- url     : https://prove2.me/theorems/a3fe4e76-9c9f-4bff-924d-4e998d999555
-- title:
--   Cong NIndex: exists finset
-- statement:
--   The Cong NIndex construction uses the exists finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitsFiniteCosets.lean#L66-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitsFiniteCosets.lean#L66-L89

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CongNIndex.exists_finset (N : ℕ) (hN : 0 < N) :
    ∃ S : Finset (AfE F E)ˣ, ∀ k ∈ intU F E, ∃ s ∈ S, s⁻¹ * k ∈ congN F E N := by sorry
