-- Prove2me | Theorems.hex_ca.hex_54.Thm_GlobalTheory_RightEnd_embed_of_cells
-- name    : GlobalTheory.RightEnd.embed_of_cells
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:55:05.424287+00:00
-- url     : https://prove2.me/theorems/ca54bf70-ce7d-5436-b3a6-42873d53c8db
-- title:
--   Right End: embed of cells
-- statement:
--   The Right End construction uses the embed of cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L476-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L476-L542

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RightEnd.embed_of_cells {m : Type}
    [Fintype m] [DecidableEq m] {W Y J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ (GL m k) W) (ψ : GL (Fin 1) k →* ℂˣ)
    (ρ : Representation ℂ (Levi k (Two m (Fin 1))) J) (N : ℕ)
    (b : Fin N ≃ SizeMatrix (Two m (Fin 1)) (Two m (Fin 1))) (S : Fin (N + 1) → Subrepresentation ρ)
    (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤)
    (hS : ∀ (t : Fin N) (f : ∀ i, (Σ j, Fin ((b t).1 i j)) ≃ Two m (Fin 1) i)
      (g : ∀ j, (Σ i, Fin ((b t).1 i j)) ≃ Two m (Fin 1) j),
      Nonempty ((subQuot (S t.succ) (S t.castSucc)).Equiv
        (cellFunctor f g (lineRep (M := Two m (Fin 1)) τ ψ))))
    (s : Bool → kˣ) (hs₀ : s false = 1) (c : ℂ)
    (hq : ∀ (d : Bool → ℕ) (f : (Σ j, Fin (d j)) ≃ m), d true = 1 → ∃ q : ℂ[X], q.eval c ≠ 0 ∧
      aeval (jac f τ (scalars (fun j => Fin (d j)) s)) q = 0)
    (j : Y →ₗ[ℂ] J)
    (hj : Function.Injective j)
    (A : Representation ℂ (GL m k × GL (Fin 1) k) Y)
    (hA : ∀ g y, j (A g y) = ρ (leviTwo k m (Fin 1) g) (j y)) (z : GL m k × GL (Fin 1) k)
    (hzs : leviTwo k m (Fin 1) z = scalars (Two m (Fin 1)) s) (hAz : ∀ y, A z y = c • y) :
    ∃ F : Y →ₗ[ℂ] W, Function.Injective F ∧ ∀ g y,
      F (A g y) = lineRep (M := Two m (Fin 1)) τ ψ (leviTwo k m (Fin 1) g) (F y) := by sorry
