-- Prove2me | Theorems.hex_7a.hex_4b.Thm_GlobalTheory_ColFilt_bijective_total_of_terms
-- name    : GlobalTheory.ColFilt.bijective_total_of_terms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:29.677379+00:00
-- url     : https://prove2.me/theorems/7a4b734b-ed16-585e-9cb1-42e37392e208
-- title:
--   Col Filt: bijective total of terms
-- statement:
--   The Col Filt construction uses the bijective total of terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L420-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L420-L452

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
open GlobalTheory.EtC

theorem GlobalTheory.ColFilt.bijective_total_of_terms : ∀ (R : Type) [CommRing R] (D : HomologicalComplex₂ (Shv R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [D.HasTotal (ComplexShape.up ℤ)], (∀ p k, 0 < p ∨ 0 < k → IsZero ((D.X p).X k)) →
    ∀ (L : Cx R) [L.IsStrictlyLE 0] {J : Type} [Finite J] (Ij : J → Cx R) [∀ j, (Ij j).IsStrictlyGE 0]
      (I : Cx R) [I.IsStrictlyGE 0] (e : J → ℤ)
      (Φ : ∀ n, (∀ j, Cochain L (Ij j) (n - e j)) →+ Cochain (D.total (ComplexShape.up ℤ)) I n),
    (∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ (n - e j) (m - e j) (α j)) = δ n m (Φ n α)) →
    (∀ (p n : ℤ) (α : ∀ j, Cochain L (Ij j) (n - e j)), (∀ j c q hq, p < c → (α j).v c q hq = 0) →
      ∀ (c k t : ℤ) (h : c + k = t) q hq, p < c → D.ιTotal (ComplexShape.up ℤ) c k t h ≫ (Φ n α).v t q hq = 0) →
    (∀ p ≤ (0 : ℤ), ∃ ψ : ∀ m, (∀ j, CohomologyClass (sgl (L.X p)) (Ij j) (m - e j)) → CohomologyClass (D.X p) I m,
      (∀ m, Function.Bijective (ψ m)) ∧
      ∀ n m, n + p = m → ∀ α : ∀ j, Cochain L (Ij j) (n - e j), (∀ j c q hq, p < c → (α j).v c q hq = 0) →
        ∀ (a : ∀ j, Cocycle (sgl (L.X p)) (Ij j) (m - e j)) (b : Cocycle (D.X p) I m),
          (∀ j q hq hq', sglι (L.X p) ≫ (a j).1.v 0 q hq = (α j).v p q hq') →
          (∀ (k t : ℤ) (h : p + k = t) q hq hq',
            b.1.v k q hq = D.ιTotal (ComplexShape.up ℤ) p k t h ≫ (Φ n α).v t q hq') →
          ψ m (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) →
    ∀ (n : ℤ) (φ : (∀ j, CohomologyClass L (Ij j) (n - e j)) → CohomologyClass (D.total (ComplexShape.up ℤ)) I n),
      (∀ (a : ∀ j, Cocycle L (Ij j) (n - e j)) (b : Cocycle (D.total (ComplexShape.up ℤ)) I n),
        b.1 = Φ n (fun j => (a j).1) → φ (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) →
      Function.Bijective φ := by sorry
