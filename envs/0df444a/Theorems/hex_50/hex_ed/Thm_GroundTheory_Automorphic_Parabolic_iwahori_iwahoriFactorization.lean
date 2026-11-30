-- Prove2me | Theorems.hex_50.hex_ed.Thm_GroundTheory_Automorphic_Parabolic_iwahori_iwahoriFactorization
-- name    : GroundTheory.Automorphic.Parabolic.iwahori_iwahoriFactorization
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:18:47.452232+00:00
-- url     : https://prove2.me/theorems/50ed7ccb-f208-50c6-ac1d-b1380ee05bdb
-- title:
--   Parabolic: iwahori iwahori Factorization
-- statement:
--   The Parabolic construction uses the iwahori iwahori Factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/IwahoriFactorization.lean#L346-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/IwahoriFactorization.lean#L346-L353

import Mathlib
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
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
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
local notation "ϖ" => ((GLnLocal.uniformizer F : 𝒪[F]) : F)

theorem GroundTheory.Automorphic.Parabolic.iwahori_iwahoriFactorization (hβ : Monotone β) :
    ∀ k ∈ iwahori F n, ∃ z ∈ iwahori F n ⊓ oppositeUnipotentRadical F n β,
      ∃ y ∈ iwahori F n ⊓ levi F n β, ∃ x ∈ iwahori F n ⊓ unipotentRadical F n β,
        k = z * y * x := by sorry
