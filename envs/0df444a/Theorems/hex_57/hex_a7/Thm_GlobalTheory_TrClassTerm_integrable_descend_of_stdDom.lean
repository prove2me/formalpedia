-- Prove2me | Theorems.hex_57.hex_a7.Thm_GlobalTheory_TrClassTerm_integrable_descend_of_stdDom
-- name    : GlobalTheory.TrClassTerm.integrable_descend_of_stdDom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:16:31.629829+00:00
-- url     : https://prove2.me/theorems/57a74746-0e4b-5726-82e0-ca8c29efc2c4
-- title:
--   Tr Class Term: integrable descend of std Dom
-- statement:
--   The Tr Class Term construction uses the integrable descend of std Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalClassTermEqVolumeMulProdOrbitalIntegrals.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalClassTermEqVolumeMulProdOrbitalIntegrals.lean#L21-L30

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Definitions.hex_b1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefinedStatement
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolumeStatement
import Definitions.hex_d5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermEqVolumeMulOrbitalIntegralStatement
import Definitions.hex_3d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCentralizerMeasuresFromUnitaryTorusStatement
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalClassTermEqVolumeMulProdOrbitalIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrClassTerm

theorem GlobalTheory.TrClassTerm.integrable_descend_of_stdDom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ]
    {μ : Measure G} {φ : G → ℂ} (hi : LeftInv Γ φ) (h : IntegrableOn φ (stdDom Γ) μ) :
    Integrable (descend Γ φ) (quotMeasure Γ μ) ∧
      ∫ q, descend Γ φ q ∂quotMeasure Γ μ = ∫ x in stdDom Γ, φ x ∂μ := by sorry
