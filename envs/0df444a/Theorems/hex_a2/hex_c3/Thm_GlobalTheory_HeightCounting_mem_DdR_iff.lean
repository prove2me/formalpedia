-- Prove2me | Theorems.hex_a2.hex_c3.Thm_GlobalTheory_HeightCounting_mem_DdR_iff
-- name    : GlobalTheory.HeightCounting.mem_DdR_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:32.086456+00:00
-- url     : https://prove2.me/theorems/a2c399be-a821-54bf-900e-8240f0542937
-- title:
--   Height Counting: mem Dd R iff
-- statement:
--   The Height Counting construction uses the mem Dd R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L155-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L155-L169

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) (g : GQ l) {K₁ K₂ : FinExt l} (hK : ∀ x, x ∈ K₁.1 ↔ g x ∈ K₂.1)
include hK
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] LL V] {ρ₁ : Representation LL ↥(GK K₁) V} {ρ₂ : Representation LL ↥(GK K₂) V}
variable (hρ : ∀ (σ₁ : ↥(GK K₁)) (σ₂ : ↥(GK K₂)), (σ₂ : GQ l) * g = g * σ₁ → ρ₁ σ₁ = ρ₂ σ₂)
include hρ

theorem GlobalTheory.HeightCounting.mem_DdR_iff (x : V ⊗[ℚ_[l]] P.R.BdR) :
    x ∈ DdR (P.PD K₁) ρ₁ ↔ rightCongr LL V (P.actQdR g).toLinearEquiv x ∈ DdR (P.PD K₂) ρ₂ := by sorry
