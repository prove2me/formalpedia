-- Prove2me | Theorems.hex_7f.hex_2f.Thm_GlobalTheory_KZ_ES_RootGal_exists_primitive
-- name    : GlobalTheory.KZ.ES.RootGal.exists_primitive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:44:58.41724+00:00
-- url     : https://prove2.me/theorems/7f2fb890-b9d6-4adb-a05d-8bfd34eab3e2
-- title:
--   Root Gal: exists primitive
-- statement:
--   The Root Gal construction uses the exists primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L184-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L184-L201

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.RootGal.exists_primitive (X : Tower Ω ε) (M₀ M : ℕ) (hM : 0 < M) (hd : M₀ ∣ M) :
    ∃ f₀, Lev X M f₀ ∧ ∀ f, Lev X M f → algebraMap X.K (AlgebraicClosure X.K) f ∈
      (levF X M₀)⟮algebraMap X.K (AlgebraicClosure X.K) f₀⟯ := by sorry
