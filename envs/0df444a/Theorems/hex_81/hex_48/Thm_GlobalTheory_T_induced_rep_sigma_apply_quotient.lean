-- Prove2me | Theorems.hex_81.hex_48.Thm_GlobalTheory_T_induced_rep_sigma_apply_quotient
-- name    : GlobalTheory.T.induced_rep_sigma_apply_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:51.309594+00:00
-- url     : https://prove2.me/theorems/8148a38f-fb15-5c9e-87b7-a4a7907e488b
-- title:
--   T: induced rep sigma apply quotient
-- statement:
--   The T construction uses the induced rep sigma apply quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepSigmaApplyQuotientStatement.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepSigmaApplyQuotientStatement.lean#L8-L18

import Mathlib
import Definitions.hex_c1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepSigmaApplyQuotient
import Mathlib
import Definitions.hex_7c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRelParabColEq
import Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepSigmaApplyQuotientStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellDetFirst
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.induced_rep_sigma_apply_quotient : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (p : relParab k (colEq u v)) (w : ℂ ⊗[ℂ] ℂ),
    sigmaC χ₁ χ₂ u v p (Submodule.Quotient.mk w) =
    (((χ₂ * absPow k ((v : ℂ) / 2)) (GeneralLinearGroup.det (p.1 true)) *
      deltaHalf k (Two (Fin u) (Fin v))
        (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩) *
      (χ₁ (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
          ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ false)) *
        (χ₂ * absPow k (-(1 / 2))) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
          ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ true))) : ℂˣ) : ℂ) • Submodule.Quotient.mk w := by sorry
