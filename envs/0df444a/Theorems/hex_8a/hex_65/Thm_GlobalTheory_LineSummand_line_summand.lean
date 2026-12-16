-- Prove2me | Theorems.hex_8a.hex_65.Thm_GlobalTheory_LineSummand_line_summand
-- name    : GlobalTheory.LineSummand.line_summand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:52.176721+00:00
-- url     : https://prove2.me/theorems/8a650ba2-ec4a-51a6-8227-d1698f632ffc
-- title:
--   Line Summand: line summand
-- statement:
--   The Line Summand construction uses the line summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L54-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L54-L199

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
variable {O X k : Type} [CommRing O] [AddCommGroup X] [Module O X] [Field k] {p : ℕ} [CharP k p]
variable (k)

theorem GlobalTheory.LineSummand.line_summand (P : Submodule O X) (hPz : ∀ x ∈ P, ∀ c : k, c ⊗ₜ[ℤ] x = 0) (l l' : Submodule O (X ⧸ P))
    (h : IsCompl l l')
    (e : l ≃ₗ[O] (O ⧸ Ideal.span {(p : O)})) :
    ∃ (M' : Submodule k (k ⊗[ℤ] X)) (n₀ : k ⊗[ℤ] X),
      IsCompl (Submodule.span k {s | ∃ a : X, Submodule.Quotient.mk a ∈ l ∧ s = 1 ⊗ₜ a}) M' ∧
      (∀ a, ∀ x ∈ Submodule.span k {s | ∃ a : X, Submodule.Quotient.mk a ∈ l ∧ s = 1 ⊗ₜ a},
        baseChangeAction k (Module.toModuleEnd ℤ X : O →+* Module.End ℤ X) a x ∈
          Submodule.span k {s | ∃ a : X, Submodule.Quotient.mk a ∈ l ∧ s = 1 ⊗ₜ a}) ∧
      (∀ a, ∀ x ∈ M', baseChangeAction k (Module.toModuleEnd ℤ X : O →+* Module.End ℤ X) a x ∈ M') ∧
      Submodule.span k {s | ∃ a : X, Submodule.Quotient.mk a ∈ l ∧ s = 1 ⊗ₜ a} =
        Submodule.span k (Set.range fun a => baseChangeAction k (Module.toModuleEnd ℤ X : O →+* Module.End ℤ X) a n₀) ∧
      ∀ t : k ⊗[ℤ] O, tensorAction (baseChangeAction k (Module.toModuleEnd ℤ X : O →+* Module.End ℤ X)) t n₀ = 0 → t = 0 := by sorry
