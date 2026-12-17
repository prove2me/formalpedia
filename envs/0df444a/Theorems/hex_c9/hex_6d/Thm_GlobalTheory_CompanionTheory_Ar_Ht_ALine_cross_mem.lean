-- Prove2me | Theorems.hex_c9.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Ht_ALine_cross_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.ALine.cross_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:19.880484+00:00
-- url     : https://prove2.me/theorems/c96dc665-a785-5f61-8d62-9173ef0e16c5
-- title:
--   ALine: cross mem
-- statement:
--   The ALine construction uses the cross mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginCompareThird.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginCompareThird.lean#L27-L43

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareThird
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_07.hex_6a.Thm_Formalism_FN_LowerVolumeBound_cross_mem
import Theorems.hex_5d.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AddBlockData_IsFormSystem_cross_mem_96329951ee1e
import Theorems.hex_e3.hex_de.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_cross_mem_dae8c470757e
import Theorems.hex_b1.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_SectionCycle_cross_mem_b4bbd6c8875a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.ALine
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Cmp
variable {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  [∀ k, Fintype (ι₁ k)] [∀ k, Fintype (ι₂ k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Ht.ALine.cross_mem (y₁ : (Σ k, ι₁ k) → Ω) (y₂ : (Σ k, ι₂ k) → Ω) {k₁ : K₁} {k₂ : K₂}
    (a₁ b₁ : ι₁ k₁) (a₂ b₂ : ι₂ k₂)
    (h : y₁ ⟨k₁, a₁⟩ * y₂ ⟨k₂, b₂⟩ = y₁ ⟨k₁, b₁⟩ * y₂ ⟨k₂, a₂⟩) :
    (X (joinInl ι₁ ι₂ ⟨k₁, a₁⟩) * X (joinInr ι₁ ι₂ ⟨k₂, b₂⟩) +
        -(X (joinInl ι₁ ι₂ ⟨k₁, b₁⟩) * X (joinInr ι₁ ι₂ ⟨k₂, a₂⟩)) : MRing (joinIdx ι₁ ι₂)) ∈
      mCoordIdeal (joinVec y₁ y₂) := by sorry
