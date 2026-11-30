-- Prove2me | Theorems.hex_6a.hex_3b.Thm_GlobalTheory_PadicCocycleLift_IsCocycleThree_sub
-- name    : GlobalTheory.PadicCocycleLift.IsCocycleThree.sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:28:07.245628+00:00
-- url     : https://prove2.me/theorems/6a3b3aa4-975a-43f4-95b3-849d5dbe829a
-- title:
--   Is Cocycle Three: sub
-- statement:
--   The Is Cocycle Three construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModLThreeCocycleCondition.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModLThreeCocycleCondition.lean#L64-L67

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_50.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicCocycleLift
variable {l : ℕ} [Fact l.Prime]
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.PadicCocycleLift.IsCocycleThree.sub {χ : Γ → ℤ_[l]} {c c' : Γ × Γ × Γ → ℤ_[l]} (hc : IsCocycleThree χ c)
    (hc' : IsCocycleThree χ c') : IsCocycleThree χ (fun p => c p - c' p) := by sorry
