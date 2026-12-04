-- Prove2me | Theorems.hex_56.hex_e1.Thm_GlobalTheory_DoubleCosetAdjoint_eigenvalue_inv_eq_star
-- name    : GlobalTheory.DoubleCosetAdjoint.eigenvalue_inv_eq_star
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:42:31.64561+00:00
-- url     : https://prove2.me/theorems/56e1481c-1763-540f-bef7-7701474b5d1c
-- title:
--   Double Coset Adjoint: eigenvalue inv eq star
-- statement:
--   The Double Coset Adjoint construction uses the eigenvalue inv eq star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueInvEqStar.lean#L46-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueInvEqStar.lean#L46-L78

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralMulRight
import Definitions.hex_1f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueInvEqStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.DoubleCosetAdjoint

theorem GlobalTheory.DoubleCosetAdjoint.eigenvalue_inv_eq_star : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ J : Subgroup G) [Countable Γ] (𝓕 : Set G) (φ : G → ℂ) (α : G) (R R' : Finset G) (a b : ℂ), IsFundamentalDomain Γ 𝓕 μ → Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → (∀ k ∈ J, ∀ g, φ (g * k) = φ g) → IntegrableOn (fun g => star (φ g) * φ g) 𝓕 μ → ∫ g in 𝓕, star (φ g) * φ g ∂μ ≠ 0 → Bridge.IsDC J α R → Bridge.IsDC J α⁻¹ R' → R.card = R'.card → (∀ g, ∑ γ ∈ R, φ (g * γ) = a * φ g) → (∀ g, ∑ γ ∈ R', φ (g * γ) = b * φ g) → star a = b := by sorry
