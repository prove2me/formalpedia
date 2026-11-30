-- Prove2me | Theorems.hex_a5.hex_c7.Thm_GlobalTheory_ColFilt_bijective_of_coneAcyclic
-- name    : GlobalTheory.ColFilt.bijective_of_coneAcyclic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:47.965889+00:00
-- url     : https://prove2.me/theorems/a5c740a8-d909-504e-a001-8024e2e383cb
-- title:
--   Col Filt: bijective of cone Acyclic
-- statement:
--   The Col Filt construction uses the bijective of cone Acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L125-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L125-L161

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

theorem GlobalTheory.ColFilt.bijective_of_coneAcyclic
    (hd : ∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ _ _ (α j)) = δ n m (Φ n α))
    (hc : ConeAcyclic (dPi K I e) (dC K' I') Φ) (n : ℤ)
    (φ : (∀ j, CohomologyClass K (I j) (n - e j)) → CohomologyClass K' I' n)
    (hφ : ∀ (a : ∀ j, Cocycle K (I j) (n - e j)) (b : Cocycle K' I' n), b.1 = Φ n (fun j => (a j).1) →
      φ (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) : Function.Bijective φ := by sorry
