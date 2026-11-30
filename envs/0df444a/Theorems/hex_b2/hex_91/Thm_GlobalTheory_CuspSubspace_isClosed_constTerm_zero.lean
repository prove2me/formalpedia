-- Prove2me | Theorems.hex_b2.hex_91.Thm_GlobalTheory_CuspSubspace_isClosed_constTerm_zero
-- name    : GlobalTheory.CuspSubspace.isClosed_constTerm_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:27.867412+00:00
-- url     : https://prove2.me/theorems/b2916ce0-1d7b-56e0-80b9-d70de9b6a39c
-- title:
--   Cusp Subspace: is Closed const Term zero
-- statement:
--   The Cusp Subspace construction uses the is Closed const Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalSubspaceClosedRightTranslationStable.lean#L232-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalSubspaceClosedRightTranslationStable.lean#L232-L271

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomainStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadicalStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStable
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise
open GlobalTheory GlobalTheory.CuspSubspace
open GlobalTheory.RightRegFund
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
variable {Γ : Subgroup G} [Countable Γ] {D : Set G} {r : G → G}
variable [T2Space G] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]

theorem GlobalTheory.CuspSubspace.isClosed_constTerm_zero (hD : IsFundamentalDomain Γ D μ) (hDm : MeasurableSet D)
    (hr : ∀ y, ∃ γ : Γ, r y = (γ : G) * y ∧ r y ∈ D)
    (hΓ : ∀ C : Set G, IsCompact C → (C ∩ (Γ : Set G)).Finite)
    {ν : Measure G} [IsFiniteMeasure ν] {C : Set G} (hC : IsCompact C)
    (hν : ∀ᵐ m ∂ν, ∃ γ : Γ, (γ : G)⁻¹ * m ∈ C) :
    IsClosed {F : Lp ℂ 2 (μ.restrict D) | ∀ᵐ x ∂μ, ∫ m, F (r (m * x)) ∂ν = 0} := by sorry
