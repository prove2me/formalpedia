-- Prove2me | Theorems.hex_84.hex_83.Thm_UpperTheory_finsum_quotient_norms_of_nonsplit
-- name    : UpperTheory.finsum_quotient_norms_of_nonsplit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:05.469761+00:00
-- url     : https://prove2.me/theorems/84831896-6872-5d0e-b5a4-e27a4f003d6b
-- title:
--   Upper Theory: finsum quotient norms of nonsplit
-- statement:
--   The Upper Theory construction uses the finsum quotient norms of nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FinsumQuotientNormsOfNonsplit.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FinsumQuotientNormsOfNonsplit.lean#L7-L33

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_d1.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_HsNE
import Definitions.hex_6a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NonsqMul
import Definitions.hex_5a.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_HsLaw
import Definitions.hex_a1.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FinsumQuotientNormsOfNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS

theorem UpperTheory.finsum_quotient_norms_of_nonsplit :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ¬ IsSquare (τ ^ 2 - 4) → (∃ g : Kˣ, g ∉ NE τ) ∧ ∀ f : Kˣ → ℂ, (∀ t ∈ NE τ, ∀ x, f (t * x) = f x) → ∀ g : Kˣ, g ∉ NE τ → (∑ᶠ t : Kˣ ⧸ NE τ, f t.out) = f 1 + f g := by sorry
