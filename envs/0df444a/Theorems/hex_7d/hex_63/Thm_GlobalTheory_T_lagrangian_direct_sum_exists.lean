-- Prove2me | Theorems.hex_7d.hex_63.Thm_GlobalTheory_T_lagrangian_direct_sum_exists
-- name    : GlobalTheory.T.lagrangian_direct_sum_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:18.054507+00:00
-- url     : https://prove2.me/theorems/7d6319a7-bb3c-513b-8852-606262251d61
-- title:
--   T: lagrangian direct sum exists
-- statement:
--   The T construction uses the lagrangian direct sum exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDirectSumExistsStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDirectSumExistsStatement.lean#L10-L15

import Mathlib
import Definitions.hex_81.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDirectSumExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDirectSumExistsStatement
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lagrangian_direct_sum_exists : ∀ {F : Type} [Field F] {κ : Type} [Fintype κ] (L₀ : Submodule F ((κ → F) × (κ → F))),
    (∀ a ∈ L₀, ∀ b ∈ L₀, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) → Module.finrank F L₀ = Fintype.card κ →
    ∃ L : Submodule F ((κ ⊕ κ → F) × (κ ⊕ κ → F)), (∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) ∧
      Module.finrank F L = Fintype.card (κ ⊕ κ) ∧
      ∀ w ∈ L, ∃ a ∈ L₀, ∃ b ∈ L₀, w = (Sum.elim a.1 b.1, Sum.elim a.2 (-b.2)) := by sorry
