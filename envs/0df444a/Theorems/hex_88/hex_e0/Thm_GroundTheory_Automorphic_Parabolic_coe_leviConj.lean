-- Prove2me | Theorems.hex_88.hex_e0.Thm_GroundTheory_Automorphic_Parabolic_coe_leviConj
-- name    : GroundTheory.Automorphic.Parabolic.coe_leviConj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:17.943939+00:00
-- url     : https://prove2.me/theorems/88e0226c-8a64-5f2e-bac3-b698045604e1
-- title:
--   Parabolic: coe levi Conj
-- statement:
--   The Parabolic construction uses the coe levi Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L72-L74

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.coe_leviConj (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) (m : levi F n δ) :
    ((leviConj w h m : levi F n β) : GL (Fin n) F) = permGL F w * m * (permGL F w)⁻¹ := by sorry
