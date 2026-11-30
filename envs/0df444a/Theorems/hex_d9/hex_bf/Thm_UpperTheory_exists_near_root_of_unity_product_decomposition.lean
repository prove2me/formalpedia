-- Prove2me | Theorems.hex_d9.hex_bf.Thm_UpperTheory_exists_near_root_of_unity_product_decomposition
-- name    : UpperTheory.exists_near_root_of_unity_product_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:18:03.292121+00:00
-- url     : https://prove2.me/theorems/d9bf9c6a-2582-5dd7-a8b5-44b643a6fe9c
-- title:
--   Upper Theory: exists near root of unity product decomposition
-- statement:
--   The Upper Theory construction uses the exists near root of unity product decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsNearRootOfUnityProductDecomposition.lean#L114-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsNearRootOfUnityProductDecomposition.lean#L114-L232

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_e1.hex_e5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFactorizationNearRootOfUnityHenselian
import Definitions.hex_6c.hex_10.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsTwoChartAdjoinRootLaurent
import Definitions.hex_8e.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicLaurentPolynomialNearRootOfUnity
import Definitions.hex_32.hex_85.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RootsOfUnityLiftModNilpotentUnique
import Definitions.hex_24.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsNearRootOfUnityProductDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et

theorem UpperTheory.exists_near_root_of_unity_product_decomposition :
    ∀ (A D : Type) [CommRing A] [HenselianLocalRing A] [CommRing D] [Algebra A D] [IsDomain D] (T : TC A D), T.Int → Roots T.B → Roots T.C → ∀ (q : ℕ), IsUnit (q : A) → ∀ w : D, w ^ q - 1 ∈ mm (⊤ : Subalgebra A D) →
      ∃ u ∈ T.B, ∃ v ∈ T.C, u ^ q - 1 ∈ mm T.B ∧ v ^ q - 1 ∈ mm T.C ∧ w - u * v ∈ mm (⊤ : Subalgebra A D) := by sorry
