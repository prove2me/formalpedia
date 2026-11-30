-- Prove2me | Theorems.hex_ab.hex_8a.Thm_UpperTheory_V_mk_mem_ShaPlus_iff
-- name    : UpperTheory.V.mk_mem_ShaPlus_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:44.410575+00:00
-- url     : https://prove2.me/theorems/ab8a99da-2ac3-4e6c-b998-d135ecbe553f
-- title:
--   V: mk mem Sha Plus iff
-- statement:
--   The V construction uses the mk mem Sha Plus iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsSign.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsSign.lean#L78-L83

import Definitions.hex_8e.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LengthEqAddEigen
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open UpperTheory UpperTheory.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime]
variable [IsCMField E]

theorem UpperTheory.V.mk_mem_ShaPlus_iff (D : LData E Ω l) (e : ℕ) {σ : Ω ≃+* Ω} (h : IsConjOm σ) (z : Z1 (qzTw D (e : ℤ))) :
    Submodule.Quotient.mk z ∈ ShaPlus D e ↔ Submodule.Quotient.mk z ∈ Sha D e ∧
      ∃ m, ∀ g, z.1 (conjGS D h.isLift g) - z.1 g = qzTw D e g m - m := by sorry
