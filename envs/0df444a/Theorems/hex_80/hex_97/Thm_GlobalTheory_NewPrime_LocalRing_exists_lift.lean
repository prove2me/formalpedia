-- Prove2me | Theorems.hex_80.hex_97.Thm_GlobalTheory_NewPrime_LocalRing_exists_lift
-- name    : GlobalTheory.NewPrime.LocalRing.exists_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:57:31.617214+00:00
-- url     : https://prove2.me/theorems/809761e5-d1c5-5c4e-9906-33e982147698
-- title:
--   Local Ring: exists lift
-- statement:
--   The Local Ring construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L149-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L149-L198

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing

theorem GlobalTheory.NewPrime.LocalRing.exists_lift {R k L ι : Type} [CommRing R] [Finite R] [Field k] [Finite k] [Field L]
    [Algebra k L] [Algebra.IsAlgebraic k L] [Finite ι] (φ : R →+* k) (hφ : Function.Surjective φ)
    (π : R) (hπ : ∀ x, φ x = 0 → π ∣ x) (b : ι → L) :
    ∃ (S : Type) (_ : CommRing S) (_ : Finite S) (f : R →+* S) (ψ : S →+* L),
      Function.Injective f ∧ (∀ x, ψ (f x) = algebraMap k L (φ x)) ∧
      (∀ x, ψ x = 0 → f π ∣ x) ∧ ∀ q, ∃ s, ψ s = b q := by sorry
