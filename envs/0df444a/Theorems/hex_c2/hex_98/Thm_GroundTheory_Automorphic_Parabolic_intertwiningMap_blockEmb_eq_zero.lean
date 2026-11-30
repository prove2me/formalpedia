-- Prove2me | Theorems.hex_c2.hex_98.Thm_GroundTheory_Automorphic_Parabolic_intertwiningMap_blockEmb_eq_zero
-- name    : GroundTheory.Automorphic.Parabolic.intertwiningMap_blockEmb_eq_zero
-- status  : Open
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:03.328996+00:00
-- url     : https://prove2.me/theorems/c2985e4e-9b39-5ada-a369-5106e4f7e3a5
-- title:
--   Parabolic: intertwining Map block Emb eq zero
-- statement:
--   The Parabolic construction uses the intertwining Map block Emb eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L132-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L132-L193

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
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}
set_option maxHeartbeats 400000

theorem GroundTheory.Automorphic.Parabolic.intertwiningMap_blockEmb_eq_zero {a : Set.range δ} {V₀ : Type*} [AddCommGroup V₀]
    [Module ℂ V₀] {π₀ : Representation ℂ (GL (Fin (blockSize δ a)) F) V₀}
    (hsc : Subsingleton (JacquetModule F (blockSize δ a) (restrictFun δ (β ∘ w) a) π₀))
    (φ : Representation.IntertwiningMap π₀
      ((indRep (cellLeviSub F β δ w) (normInducing σ δ w)).comp (blockEmb F δ a))) :
    φ = 0 := by sorry
