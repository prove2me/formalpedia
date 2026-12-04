-- Prove2me | Theorems.hex_a1.hex_32.Thm_GlobalTheory_HeightCounting_bridge_indep
-- name    : GlobalTheory.HeightCounting.bridge_indep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:26:20.082725+00:00
-- url     : https://prove2.me/theorems/a1323e5d-f0e6-5f80-b401-92c1f9b9af64
-- title:
--   Height Counting: bridge indep
-- statement:
--   The Height Counting construction uses the bridge indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L253-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L253-L269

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

theorem GlobalTheory.HeightCounting.bridge_indep : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (O₁ O₂ : Type) [CommRing O₁] [Algebra ℤ_[l] O₁] [TopologicalSpace O₁] [CommRing O₂] [Algebra ℤ_[l] O₂] [TopologicalSpace O₂] (B₁ : LocBridge l E Ω (Dec (F := E) A) O₁) (B₂ : LocBridge l E Ω (Dec (F := E) A) O₂), GlobalTheory.Pst.Induces B₁ → GlobalTheory.Pst.Induces B₂ → ∀ (L : Loc.FinExt l), B₁.LL.1 ≤ L.1 → ∀ (m : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin m) ↥L.1), (B₁.IsCrysE P L r ↔ B₂.IsCrysE P L r) ∧ (B₁.IsdRE P L r ↔ B₂.IsdRE P L r) ∧ (B₁.IsPotCrysE P L r ↔ B₂.IsPotCrysE P L r) ∧ ∀ (τ : E →+* Loc.Om l) (τ₂ : ↥B₂.Kw.1 →ₐ[ℚ_[l]] ↥L.1), GlobalTheory.Pst.IsInduced B₂ τ τ₂ → ∃ τ₁ : ↥B₁.Kw.1 →ₐ[ℚ_[l]] ↥L.1, GlobalTheory.Pst.IsInduced B₁ τ τ₁ ∧ ∀ a : ℤ, B₁.multE P L r τ₁ a = B₂.multE P L r τ₂ a := by sorry
