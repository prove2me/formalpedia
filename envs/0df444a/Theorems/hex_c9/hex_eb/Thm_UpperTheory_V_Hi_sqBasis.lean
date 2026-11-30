-- Prove2me | Theorems.hex_c9.hex_eb.Thm_UpperTheory_V_Hi_sqBasis
-- name    : UpperTheory.V.Hi.sqBasis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:44:04.515302+00:00
-- url     : https://prove2.me/theorems/c9eb9048-5179-5fb6-a67f-2df2399379c5
-- title:
--   Hi: sq Basis
-- statement:
--   The Hi construction uses the sq Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/SqBasis.lean#L56-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/SqBasis.lean#L56-L170

import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_62.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BideterminantRowWeightDominance
import Definitions.hex_6d.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BideterminantAntidiagEvalWeightUnitSupport
import Definitions.hex_be.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SqBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Branching Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi

theorem UpperTheory.V.Hi.sqBasis (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K))
    (n : ℕ) (lam : DomWeight n) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k0 : κ) (b : Module.Basis κ K (nablaSq K n lam)) (μ : κ → Fin n → ℤ),
      (∀ (c : O), c ≠ 0 → ∀ g : GL (Fin n) O, (∀ i j, c ∣ (g.val - 1) i j) → ∀ i j, ∃ x,
        b.repr (sqRep K n lam (GeneralLinearGroup.map (algebraMap O K) g) (b j)) i =
          (if i = j then 1 else 0) + algebraMap O K (c * x)) ∧
      (∀ g : GL (Fin n) K, (∀ i j, j < i → g.val i j = 0) → ∀ j,
        b.repr (sqRep K n lam g (b j)) k0 = if j = k0 then ∏ i, g.val i i ^ μ k0 i else 0) ∧
      (∀ (g : GL (Fin n) K) (t : Fin n → K), g.val = diagonal t → ∀ j, sqRep K n lam g (b j) = (∏ i, t i ^ μ j i) • b j) ∧
      (∀ i, μ k0 i = lam.w i.rev) ∧
      (∀ j (a : Fin n → ℤ), Antitone a → ∑ i, a i * μ k0 i ≤ ∑ i, a i * μ j i) ∧
      ∀ j, j ≠ k0 → ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * μ k0 i < ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * μ j i := by sorry
