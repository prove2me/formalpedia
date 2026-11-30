-- Prove2me | Theorems.hex_c6.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkApply
-- name    : UpperTheory.V.AlgebraTools.hkApply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:23.200597+00:00
-- url     : https://prove2.me/theorems/c65d7aef-2190-46d6-89c5-1e8304255f58
-- title:
--   Algebra Tools: hk Apply
-- statement:
--   The Algebra Tools construction uses the hk Apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwHkApply.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwHkApply.lean#L19-L32

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_DcSumEqOfMk
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.hkApply :
    ∀ (A G M : Type) [CommRing A] [Group G] [AddCommGroup M] [Module A M] (ρ : Representation A G M) (K K' : Subgroup G) (x : G), FinOrb K K' x → (∀ v : fixd ρ K', (hk2 ρ K K' x v : M) = dc ρ K K' x v) ∧ (∀ s : Finset G, (∀ y ∈ s, (y : G ⧸ K') ∈ MulAction.orbit K (x : G ⧸ K')) → (∀ q ∈ MulAction.orbit K (x : G ⧸ K'), ∃! y, y ∈ s ∧ (y : G ⧸ K') = q) → ∀ v : fixd ρ K', (hk2 ρ K K' x v : M) = ∑ y ∈ s, ρ y v) ∧ ∀ a ∈ K, ∀ b ∈ K', hk2 ρ K K' (a * x * b) = hk2 ρ K K' x := by sorry
