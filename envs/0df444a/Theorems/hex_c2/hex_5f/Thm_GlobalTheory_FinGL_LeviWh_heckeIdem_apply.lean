-- Prove2me | Theorems.hex_c2.hex_5f.Thm_GlobalTheory_FinGL_LeviWh_heckeIdem_apply
-- name    : GlobalTheory.FinGL.LeviWh.heckeIdem_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:46:22.4258+00:00
-- url     : https://prove2.me/theorems/c25f4de2-7ed3-4292-90e1-97779e7cfd4a
-- title:
--   Levi Wh: hecke Idem apply
-- statement:
--   The Levi Wh construction uses the hecke Idem apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean#L16-L18

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {H : Type} [Group H] (U : Subgroup H) [Fintype U] (χ : H → ℂ)

theorem GlobalTheory.FinGL.LeviWh.heckeIdem_apply {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V) (v : V) :
    heckeIdem U χ τ v = ((Fintype.card U : ℂ))⁻¹ • ∑ u : U, χ (u : H)⁻¹ • τ (u : H) v := by sorry
