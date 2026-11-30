-- Prove2me | Theorems.hex_cf.hex_14.Thm_GlobalTheory_PadicCocycleLift_toZModPow_eq_zero_iff
-- name    : GlobalTheory.PadicCocycleLift.toZModPow_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:40.121745+00:00
-- url     : https://prove2.me/theorems/cf14e457-fa2d-49e4-b682-c6ba2123d1f3
-- title:
--   Padic Cocycle Lift: to ZMod Pow eq zero iff
-- statement:
--   The Padic Cocycle Lift construction uses the to ZMod Pow eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModLThreeCocycleCondition.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModLThreeCocycleCondition.lean#L9-L11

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

theorem GlobalTheory.PadicCocycleLift.toZModPow_eq_zero_iff (r : ℕ) (x : ℤ_[l]) :
    PadicInt.toZModPow r x = 0 ↔ (l : ℤ_[l]) ^ r ∣ x := by sorry
