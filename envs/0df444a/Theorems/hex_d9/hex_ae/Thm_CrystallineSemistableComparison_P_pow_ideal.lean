-- Prove2me | Theorems.hex_d9.hex_ae.Thm_CrystallineSemistableComparison_P_pow_ideal
-- name    : CrystallineSemistableComparison.P.pow_ideal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:36.008493+00:00
-- url     : https://prove2.me/theorems/d9ae5e98-594e-530b-86de-e0a411a0df5b
-- title:
--   P: pow ideal
-- statement:
--   The P construction uses the pow ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L100-L104

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''

theorem CrystallineSemistableComparison.P.pow_ideal : ∀ {R : Type} [CommRing R] (I : Ideal R), (∀ N : ℕ, I ≤ Ideal.span ((fun a => a ^ N) '' (I : Set R))) → ∀ (N : ℕ) (P : R → Prop), P 0 → (∀ a b, P a → P b → P (a + b)) → (∀ r a, P a → P (r * a)) → (∀ a ∈ I, P (a ^ N)) → ∀ s ∈ I, P s := by sorry
