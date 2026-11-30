-- Prove2me | Theorems.hex_c8.hex_1b.Thm_UpperTheory_height_ker_section_le_of_cotangent_generators
-- name    : UpperTheory.height_ker_section_le_of_cotangent_generators
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:39.864748+00:00
-- url     : https://prove2.me/theorems/c81bc165-7f9a-5235-ba80-77afdf86056e
-- title:
--   Upper Theory: height ker section le of cotangent generators
-- statement:
--   The Upper Theory construction uses the height ker section le of cotangent generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/HeightKerSectionLeOfCotangentGenerators.lean#L6-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/HeightKerSectionLeOfCotangentGenerators.lean#L6-L69

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Definitions.hex_22.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_HeightKerSectionLeOfCotangentGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.height_ker_section_le_of_cotangent_generators :
    ∀ (O S : Type) [CommRing O] [IsDomain O] [CommRing S] [Algebra O S] [IsNoetherianRing S] (x : S →ₐ[O] O) (n : ℕ) (t : Fin n → S), (∀ i, x (t i) = 0) → (∀ a, x a = 0 → ∃ (e : O) (o : Fin n → O), e ≠ 0 ∧ e • a - ∑ i, o i • t i ∈ RingHom.ker x ^ 2) → (RingHom.ker x).height ≤ (n : ℕ∞) := by sorry
