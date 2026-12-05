-- Prove2me | Theorems.hex_c2.hex_14.Thm_GlobalTheory_T_k_fixed_degree_filtration_step_up
-- name    : GlobalTheory.T.k_fixed_degree_filtration_step_up
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:38:07.65634+00:00
-- url     : https://prove2.me/theorems/c214a6df-df48-50f4-8e49-6a2c1716a375
-- title:
--   T: k fixed degree filtration step up
-- statement:
--   The T construction uses the k fixed degree filtration step up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUpStatement.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUpStatement.lean#L7-L14

import Mathlib
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_2b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUpStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.k_fixed_degree_filtration_step_up : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P Q R S : ℕ) (c : ι → ℚ) (m : ℕ)
    (T₀ T : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S), T₀ ≠ 0 →
    T₀ ∈ GlobalTheory.KFixIrr.chiPart ι P Q R S c ⊓ GlobalTheory.KFixIrr.degLE ι P Q R S m →
    T ∈ GlobalTheory.KFixIrr.chiPart ι P Q R S c ⊓ GlobalTheory.KFixIrr.degLE ι P Q R S (m + 2) →
    T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S (m + 1) ⊔ Submodule.span ℂ {T' | ∃ (w : ι) (Z : Formalism.BasicNotions.TH.Mat R S),
      ∃ T₁ ∈ GlobalTheory.KFixIrr.chiPart ι P Q R S c ⊓ GlobalTheory.KFixIrr.degLE ι P Q R S m,
        T' = GlobalTheory.RealLift.atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w (Formalism.BasicNotions.TH.fockAct2 P Q R S Z) T₁} := by sorry
