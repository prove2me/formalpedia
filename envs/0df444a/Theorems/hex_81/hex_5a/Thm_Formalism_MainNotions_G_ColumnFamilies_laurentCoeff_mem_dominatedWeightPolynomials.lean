-- Prove2me | Theorems.hex_81.hex_5a.Thm_Formalism_MainNotions_G_ColumnFamilies_laurentCoeff_mem_dominatedWeightPolynomials
-- name    : Formalism.MainNotions.G.ColumnFamilies.laurentCoeff_mem_dominatedWeightPolynomials
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:04:59.588342+00:00
-- url     : https://prove2.me/theorems/815ad315-46b2-52ef-a749-f8df4512b206
-- title:
--   Column Families: laurent Coeff mem dominated Weight Polynomials
-- statement:
--   The Column Families construction uses the laurent Coeff mem dominated Weight Polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L34-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L34-L69

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  (Pr : (Fin n → ℤ) → Prop)

theorem Formalism.MainNotions.G.ColumnFamilies.laurentCoeff_mem_dominatedWeightPolynomials (y : MvPolynomial (ι × Fin n) R) (K : Finset ℤ) (yk : ℤ → MvPolynomial (ι × Fin n) R)
    (hh : ∀ (k1 : Type) [CommRing k1] (φ : R →+* k1), ∃ h h' : Matrix (Fin n) (Fin n) (LaurentPolynomial k1),
      h' * h = 1 ∧ matrixSubst LL S (LaurentPolynomial.C.comp φ) h h' y =
        ∑ k ∈ K, C (LaurentPolynomial.T k) * MvPolynomial.map (LaurentPolynomial.C.comp φ) (yk k))
    (hy : y ∈ dominatedWeightPolynomials LL S Pr) : ∀ k ∈ K, yk k ∈ dominatedWeightPolynomials LL S Pr := by sorry
