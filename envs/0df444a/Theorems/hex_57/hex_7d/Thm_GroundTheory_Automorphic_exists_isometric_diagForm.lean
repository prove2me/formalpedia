-- Prove2me | Theorems.hex_57.hex_7d.Thm_GroundTheory_Automorphic_exists_isometric_diagForm
-- name    : GroundTheory.Automorphic.exists_isometric_diagForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:04:59.960191+00:00
-- url     : https://prove2.me/theorems/577dd348-98bf-5c54-a9da-73aa7d673e75
-- title:
--   Automorphic: exists isometric diag Form
-- statement:
--   The Automorphic construction uses the exists isometric diag Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L15-L35

import Mathlib
import Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
  [Algebra.IsSeparable F A]

theorem GroundTheory.Automorphic.exists_isometric_diagForm : ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module A V]
    [FiniteDimensional A V] (h : HermitianForm F A V), finrank A V = n →
      ∃ a : Fin n → Fˣ, HermitianForm.Isometric h (diagForm a) := by sorry
