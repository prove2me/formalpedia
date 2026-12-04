-- Prove2me | Theorems.hex_ba.hex_ea.Thm_UpperTheory_V_Af_mem_KLev
-- name    : UpperTheory.V.Af.mem_KLev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:52:07.720839+00:00
-- url     : https://prove2.me/theorems/baea9344-63cf-5864-bcd0-a0e43fe1d49f
-- title:
--   Af: mem KLev
-- statement:
--   The Af construction uses the mem KLev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L17-L48

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}

theorem UpperTheory.V.Af.mem_KLev {g : GL (Fin n) (Af F)} :
    g ∈ KLev F n M ↔ (∀ a b, g a b ∈ Ohat F) ∧ (∀ a b, (g⁻¹ : GL (Fin n) (Af F)) a b ∈ Ohat F) ∧
      ∀ a b, ∃ y ∈ Ohat F, g a b - (1 : Matrix (Fin n) (Fin n) (Af F)) a b = (M : Af F) * y := by sorry
