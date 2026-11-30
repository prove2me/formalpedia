-- Prove2me | Theorems.hex_d1.hex_82.Thm_GroundTheory_Automorphic_RightCosetSpace_multiplicity_eq_finrank_intertwiners
-- name    : GroundTheory.Automorphic.RightCosetSpace.multiplicity_eq_finrank_intertwiners
-- status  : Open
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:21.320211+00:00
-- url     : https://prove2.me/theorems/d1825198-e7d1-501a-93cc-fec5f574ca3d
-- title:
--   Right Coset Space: multiplicity eq finrank intertwiners
-- statement:
--   The Right Coset Space construction uses the multiplicity eq finrank intertwiners property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCompact.lean#L144-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCompact.lean#L144-L156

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

theorem GroundTheory.Automorphic.RightCosetSpace.multiplicity_eq_finrank_intertwiners
    {s : Set (Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ)))}
    [∀ V : s, CompleteSpace (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ)))]
    (hinv : ∀ V : s, (rightRegularRep Γ μ).IsInvariant V)
    (hsum : IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))))
      fun V => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))).subtypeₗᵢ)
    (hirr : ∀ V : s, ((rightRegularRep Γ μ).restrict V (hinv V)).IsIrreducible)
    (π : Quotient (UnitaryRep.restrictSetoid (rightRegularRep Γ μ) hinv)) :
    UnitaryRep.multiplicity (rightRegularRep Γ μ) hinv π =
      Module.finrank ℂ (((rightRegularRep Γ μ).restrict π.out (hinv π.out)).intertwiners
        (rightRegularRep Γ μ)) := by sorry
