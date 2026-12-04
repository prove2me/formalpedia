-- Prove2me | Theorems.hex_66.hex_26.Thm_GroundTheory_Automorphic_Parabolic_exists_indRep_blockEmb_center
-- name    : GroundTheory.Automorphic.Parabolic.exists_indRep_blockEmb_center
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:24:09.517263+00:00
-- url     : https://prove2.me/theorems/6626063c-1610-5f38-b54c-279d04572996
-- title:
--   Parabolic: exists ind Rep block Emb center
-- statement:
--   The Parabolic construction uses the exists ind Rep block Emb center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L401-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L401-L410

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
universe u
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.exists_indRep_blockEmb_center [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b) {a : Set.range δ}
    {z : GL (Fin (blockSize δ a)) F} (hz : z ∈ Subgroup.center (GL (Fin (blockSize δ a)) F)) :
    ∃ c : ℂ, ∀ f, indRep (cellLeviSub F β δ w) (normInducing σ δ w) (blockEmb F δ a z) f = c • f := by sorry
