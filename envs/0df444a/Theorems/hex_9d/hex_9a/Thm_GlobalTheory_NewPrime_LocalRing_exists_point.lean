-- Prove2me | Theorems.hex_9d.hex_9a.Thm_GlobalTheory_NewPrime_LocalRing_exists_point
-- name    : GlobalTheory.NewPrime.LocalRing.exists_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:57:34.446036+00:00
-- url     : https://prove2.me/theorems/9d9a05f6-7ec4-5696-bac9-f38edd148419
-- title:
--   Local Ring: exists point
-- statement:
--   The Local Ring construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L65-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L65-L119

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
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

theorem GlobalTheory.NewPrime.LocalRing.exists_point {ι L : Type} [Fintype ι] [Field L] [Infinite L] (K : Set ι)
    (F : MvPolynomial ι L) (m : ι →₀ ℕ) (hK : ∀ q ∈ K, m q = 0) (hm : F.coeff m ≠ 0) :
    ∃ b : ι → L, (∀ q ∈ K, b q = 0) ∧ (∀ q ∉ K, b q ≠ 0) ∧
      (MvPolynomial.aeval (fun q => C (b q) * X) F : L[X]).coeff m.degree ≠ 0 := by sorry
