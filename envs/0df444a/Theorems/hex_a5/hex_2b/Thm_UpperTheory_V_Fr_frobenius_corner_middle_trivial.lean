-- Prove2me | Theorems.hex_a5.hex_2b.Thm_UpperTheory_V_Fr_frobenius_corner_middle_trivial
-- name    : UpperTheory.V.Fr.frobenius_corner_middle_trivial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:09:43.655689+00:00
-- url     : https://prove2.me/theorems/a52b2105-4f58-4ad0-8762-295b2571e1b4
-- title:
--   Fr: frobenius corner middle trivial
-- statement:
--   The Fr construction uses the frobenius corner middle trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrobeniusCornerMiddleTrivial.lean#L28-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrobeniusCornerMiddleTrivial.lean#L28-L81

import Definitions.hex_fe.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CornerUnits
import Definitions.hex_d3.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AbEval
import Definitions.hex_c9.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerMiddleTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.frobenius_corner_middle_trivial :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra O D] [IsCO O D], (∀ c ∈ maximalIdeal O, algebraMap O D c = 0) → ∀ χ : F.G0 →* D, AdicCont (maximalIdeal D) χ → (∀ g, χ g - 1 ∈ maximalIdeal D) → (∀ g, χ (F.star g) = χ g) → (∀ v g, g ∈ F.Iv v → F.Ψ (F.loc v g) = 1 → χ (F.loc0 v g) = 1) → ∀ g, χ g = 1 := by sorry
