-- Prove2me | Theorems.hex_8e.hex_3e.Thm_GlobalTheory_KroneckerCongruence_eOm_level
-- name    : GlobalTheory.KroneckerCongruence.eOm_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:25:33.884474+00:00
-- url     : https://prove2.me/theorems/8e3e5f16-60d4-5387-9994-e53760757abf
-- title:
--   Kronecker Congruence: e Om level
-- statement:
--   The Kronecker Congruence construction uses the e Om level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L174-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L174-L185

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KroneckerCongruence.eOm_level (X : Tower Ω ε) (M : ℕ) (f : X.K) (hf : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) f = f)
    (r : ℚ) (hr : (X.exp f).coeff r ≠ 0) : eOm ε (r * M) = 1 := by sorry
