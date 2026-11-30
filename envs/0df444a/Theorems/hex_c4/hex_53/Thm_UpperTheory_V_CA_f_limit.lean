-- Prove2me | Theorems.hex_c4.hex_53.Thm_UpperTheory_V_CA_f_limit
-- name    : UpperTheory.V.CA.f_limit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:30.715069+00:00
-- url     : https://prove2.me/theorems/c4538665-9618-5bc6-a406-b2b59c469bee
-- title:
--   CA: f limit
-- statement:
--   The CA construction uses the f limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/FLimit.lean#L224-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/FLimit.lean#L224-L254

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_8e.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.f_limit :
    ∀ {B G : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (S : Set (MonoidAlgebra B G)) (c : ℕ), (∀ U : OpenNormalSubgroup G, ∃ s : Finset G, s.card ≤ c ∧ ∀ y : MonoidAlgebra B G, ∃ z ∈ Submodule.span B ((fun g => MonoidAlgebra.single g (1 : B)) '' (s : Set G)), y - z ∈ TwoSidedIdeal.span (S ∪ {z | ∃ a ∈ maximalIdeal B ^ 1, z = MonoidAlgebra.single 1 a} ∪ {z | ∃ u ∈ U, z = MonoidAlgebra.single u 1 - 1})) → ∃ s : Finset G, s.card ≤ c ∧ (∀ y : MonoidAlgebra B G, ∃ z ∈ Submodule.span B ((fun g => MonoidAlgebra.single g (1 : B)) '' (s : Set G)), y - z ∈ closureIdeal (maximalIdeal B) S) ∧ ∀ N : ℕ, ∃ U : OpenNormalSubgroup G, ∀ u ∈ U, ∃ z ∈ (maximalIdeal B ^ N) • (⊤ : Submodule B (MonoidAlgebra B G)), MonoidAlgebra.single u 1 - 1 - z ∈ closureIdeal (maximalIdeal B) S := by sorry
