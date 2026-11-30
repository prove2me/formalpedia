-- Prove2me | Theorems.hex_bc.hex_e7.Thm_UpperTheory_V_Two_supIndex
-- name    : UpperTheory.V.Two.supIndex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:50.025732+00:00
-- url     : https://prove2.me/theorems/bce71376-5ddb-5d09-89a4-5bdd1f83c0c9
-- title:
--   Two: sup Index
-- statement:
--   The Two construction uses the sup Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/SupIndex.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/SupIndex.lean#L31-L49

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_41.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_SupIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise

theorem UpperTheory.V.Two.supIndex :
    ∀ (Γ : Type) [Group Γ] (K W D : Subgroup Γ) [K.Normal] [W.Normal], W.index ≠ 0 → (K ⊔ D).index ≠ 0 → ((W ⊓ K) ⊔ D).index ≠ 0 ∧ ((W ⊓ K) ⊔ D).index ≤ W.index * (K ⊔ D).index := by sorry
