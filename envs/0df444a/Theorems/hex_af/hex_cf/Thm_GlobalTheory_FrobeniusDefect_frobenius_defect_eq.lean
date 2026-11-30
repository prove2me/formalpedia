-- Prove2me | Theorems.hex_af.hex_cf.Thm_GlobalTheory_FrobeniusDefect_frobenius_defect_eq
-- name    : GlobalTheory.FrobeniusDefect.frobenius_defect_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:27.032159+00:00
-- url     : https://prove2.me/theorems/afcfc79f-954c-4c88-aa34-71fcdb1ae002
-- title:
--   Frobenius Defect: frobenius defect eq
-- statement:
--   The Frobenius Defect construction uses the frobenius defect eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L65-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L65-L154

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.FrobeniusDefect.frobenius_defect_eq (R : Type) [CommRing R] (φ σ : R →+* R) (d N k : ℕ) (lr e e₀ : R)
    (Q Q' B B' A₀ A₀' ε : Matrix (Fin d) (Fin d) R)
    (hlr : ∀ x : R, lr * x = 0 → x = 0) (hev : ∃ v : Rˣ, e = lr * v) (he₀v : ∃ v : Rˣ, e₀ = lr * v)
    (hφσ : ∀ x, φ (σ x) = σ (φ x)) (hφlr : φ lr = lr) (hσlr : σ lr = lr) (hσe₀ : σ e₀ = e₀)
    (hA₀σ : A₀.map σ = A₀)
    (hQQ' : Q * Q' = lr ^ (2 * k) • (1 : Matrix (Fin d) (Fin d) R))
    (hBB' : B * B' = e ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) R))
    (hAA' : A₀ * A₀' = e₀ ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) R))
    (hQA : e ^ N • (Q * A₀) = e₀ ^ N • (B * Q.map φ))
    (hεB : e ^ N • (ε * B.map σ) = σ e ^ N • (B * ε.map φ)) :
    e₀ ^ (2 * N) • (Q' * ε * Q.map σ - lr ^ (2 * k) • (1 : Matrix (Fin d) (Fin d) R)) =
      A₀ * (Q' * ε * Q.map σ - lr ^ (2 * k) • (1 : Matrix (Fin d) (Fin d) R)).map φ * A₀' := by sorry
