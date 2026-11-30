-- Prove2me | Theorems.hex_c5.hex_5e.Thm_GroundTheory_Automorphic_RightCosetSpace_traceFormula_of_isLocallyConstant
-- name    : GroundTheory.Automorphic.RightCosetSpace.traceFormula_of_isLocallyConstant
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:06.787866+00:00
-- url     : https://prove2.me/theorems/c55ee36d-1748-585d-988a-15b2a2ed9c0e
-- title:
--   Right Coset Space: trace Formula of is Locally Constant
-- statement:
--   The Right Coset Space construction uses the trace Formula of is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCompact.lean#L206-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCompact.lean#L206-L230

import Mathlib
import Definitions.hex_7e.hex_d8.Def_GroundTheory_AutomorphicForms_DiscreteDecomposition
import Definitions.hex_bd.hex_3f.Def_GroundTheory_AutomorphicForms_TraceFormulaSpectral
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_TraceFormulaMultiplicity
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.traceFormula_of_isLocallyConstant [TotallyDisconnectedSpace G]
    (f : CompactlySupportedContinuousMap G ℂ) (hf : IsLocallyConstant (f : G → ℂ))
    {s : Set (Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ)))}
    [∀ V : s, CompleteSpace (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ)))]
    (hinv : ∀ V : s, (rightRegularRep Γ μ).IsInvariant V)
    (hsum : IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))))
      fun V => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))).subtypeₗᵢ)
    (hirr : ∀ V : s, ((rightRegularRep Γ μ).restrict V (hinv V)).IsIrreducible)
    (r : ConjClasses Γ → Γ) (hr : ∀ c, ConjClasses.mk (r c) = c)
    (ν : ∀ c : ConjClasses Γ, Measure (Subgroup.centralizer {((r c : Γ) : G)}))
    (hν : ∀ c, (ν c).IsHaarMeasure)
    (ρ : ∀ c : ConjClasses Γ, Measure (RightCosetSpace (Subgroup.centralizer {((r c : Γ) : G)})))
    (hρ : ∀ c, IsWeilMeasure (Subgroup.centralizer {((r c : Γ) : G)}) μ (ν c) (ρ c)) :
    HasSum (fun π : Quotient (UnitaryRep.restrictSetoid (rightRegularRep Γ μ) hinv) =>
        (UnitaryRep.multiplicity (rightRegularRep Γ μ) hinv π : ℂ) *
          trace (((rightRegularRep Γ μ).restrict π.out (hinv π.out)).integrated μ
            (UnitaryRep.ccToL1 μ f)))
      (trace ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) ∧
    HasSum (fun c : ConjClasses Γ =>
        (quotientMeasure (centralizerLattice Γ ((r c : Γ) : G)) (ν c) univ).toReal •
          ∫ y, conjOrbitFun (Subgroup.centralizer {((r c : Γ) : G)}) le_rfl f y ∂ρ c)
      (trace ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) ∧
    ∀ c, Integrable (conjOrbitFun (Subgroup.centralizer {((r c : Γ) : G)}) le_rfl f) (ρ c) := by sorry
