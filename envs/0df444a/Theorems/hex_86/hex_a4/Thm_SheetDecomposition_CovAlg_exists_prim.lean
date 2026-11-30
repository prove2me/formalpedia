-- Prove2me | Theorems.hex_86.hex_a4.Thm_SheetDecomposition_CovAlg_exists_prim
-- name    : SheetDecomposition.CovAlg.exists_prim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:35.00205+00:00
-- url     : https://prove2.me/theorems/86a42c1d-2289-599a-ad30-fa50362183d8
-- title:
--   Cov Alg: exists prim
-- statement:
--   The Cov Alg construction uses the exists prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean#L24-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean#L24-L79

import Mathlib
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovAlg
open Polynomial

theorem SheetDecomposition.CovAlg.exists_prim (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [CharZero Ω] [Algebra Ω₀ Ω] (d : ℕ) (hd : 0 < d)
    (hfin : Module.finrank Ω₀ Ω = d) {σ : Type} [Fintype σ] (t : σ → Ω)
    (ht : Algebra.adjoin Ω₀ (Set.range t) = ⊤) (γ : Ω) :
    ∃ (θ : Ω) (T : Set Ω₀), T.Finite ∧ ∀ (R : Type) [CommRing R] (i : R →+* Ω₀), Function.Injective i →
      T ⊆ Set.range i → ∃ (a : Fin d → R) (cf : σ → Fin d → R) (G : R[X]) (Q : MvPolynomial σ R),
        (mon a).Separable ∧ (∀ F : R[X], eval₂ ((algebraMap Ω₀ Ω).comp i) θ F = 0 ↔ mon a ∣ F) ∧
        (∀ s, eval₂ ((algebraMap Ω₀ Ω).comp i) θ (low (cf s)) = t s) ∧
        eval₂ ((algebraMap Ω₀ Ω).comp i) θ G = γ ∧ MvPolynomial.eval₂ ((algebraMap Ω₀ Ω).comp i) t Q = θ := by sorry
