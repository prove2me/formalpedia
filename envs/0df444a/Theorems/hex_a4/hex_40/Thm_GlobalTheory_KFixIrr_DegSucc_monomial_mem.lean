-- Prove2me | Theorems.hex_a4.hex_40.Thm_GlobalTheory_KFixIrr_DegSucc_monomial_mem
-- name    : GlobalTheory.KFixIrr.DegSucc.monomial_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:43.942434+00:00
-- url     : https://prove2.me/theorems/a440d495-7de4-538c-87ee-1f6b9df3aa5c
-- title:
--   Deg Succ: monomial mem
-- statement:
--   The Deg Succ construction uses the monomial mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeSuccSpanMultiplication.lean#L26-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeSuccSpanMultiplication.lean#L26-L76

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.DegSucc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.DegSucc.monomial_mem (k : ℕ) (g : ι → (Ln P Q R S →₀ ℕ)) (a : ι → ℂ)
    (h : ∑ w, ((g w).sum fun _ e => e) ≤ k + 1) :
    PiTensorProduct.tprod ℂ (fun w => (monomial (g w) (a w) : Formalism.BasicNotions.TH.Pol P Q R S)) ∈
      GlobalTheory.KFixIrr.degLE ι P Q R S k ⊔ Submodule.span ℂ
      {T' | ∃ (w : ι) (l : Formalism.BasicNotions.TH.Ln P Q R S), ∃ T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S k,
        T' = GlobalTheory.RealLift.atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w
          (LinearMap.mulLeft ℂ (MvPolynomial.X l : Formalism.BasicNotions.TH.Pol P Q R S)) T} := by sorry
