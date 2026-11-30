-- Prove2me | Theorems.hex_61.hex_5e.Thm_GlobalTheory_ColFilt_coneAcyclic_of_bijective
-- name    : GlobalTheory.ColFilt.coneAcyclic_of_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:13:32.800267+00:00
-- url     : https://prove2.me/theorems/615eb7d4-6dd9-4fb4-a14a-4080e46e8b47
-- title:
--   Col Filt: cone Acyclic of bijective
-- statement:
--   The Col Filt construction uses the cone Acyclic of bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L163-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L163-L192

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
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {J : Type*} {K K' I' : CochainComplex C ℤ} {I : J → CochainComplex C ℤ} {e : J → ℤ}
  (Φ : ∀ n, (∀ j, Cochain K (I j) (n - e j)) →+ Cochain K' I' n)

theorem GlobalTheory.ColFilt.coneAcyclic_of_bijective
    (hd : ∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ _ _ (α j)) = δ n m (Φ n α))
    (φ : ∀ n, (∀ j, CohomologyClass K (I j) (n - e j)) → CohomologyClass K' I' n)
    (hφ : ∀ n (a : ∀ j, Cocycle K (I j) (n - e j)) (b : Cocycle K' I' n), b.1 = Φ n (fun j => (a j).1) →
      φ n (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b)
    (hb : ∀ n, Function.Bijective (φ n)) : ConeAcyclic (dPi K I e) (dC K' I') Φ := by sorry
