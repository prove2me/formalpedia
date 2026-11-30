-- Prove2me | Theorems.hex_57.hex_b5.Thm_UpperTheory_V_mk_mem_ShaMinus_iff
-- name    : UpperTheory.V.mk_mem_ShaMinus_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:40.979147+00:00
-- url     : https://prove2.me/theorems/57b52b05-78a7-47dc-ab57-57bd945da3b6
-- title:
--   V: mk mem Sha Minus iff
-- statement:
--   The V construction uses the mk mem Sha Minus iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsSign.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsSign.lean#L85-L90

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

theorem UpperTheory.V.mk_mem_ShaMinus_iff (D : LData E Ω l) (e : ℕ) {σ : Ω ≃+* Ω} (h : IsConjOm σ) (z : Z1 (qzTw D (e : ℤ))) :
    Submodule.Quotient.mk z ∈ ShaMinus D e ↔ Submodule.Quotient.mk z ∈ Sha D e ∧
      ∃ m, ∀ g, z.1 (conjGS D h.isLift g) + z.1 g = qzTw D e g m - m := by sorry
