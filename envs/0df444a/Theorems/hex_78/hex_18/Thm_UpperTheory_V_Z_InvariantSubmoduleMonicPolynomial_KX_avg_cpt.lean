-- Prove2me | Theorems.hex_78.hex_18.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_avg_cpt
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.avg_cpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:45.303031+00:00
-- url     : https://prove2.me/theorems/7818c66a-d21e-4d68-b408-ee4827b10b89
-- title:
--   KX: avg cpt
-- statement:
--   The KX construction uses the avg cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L131-L139

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.avg_cpt {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (U Kc : Subgroup G) [CompactSpace U] [CompactSpace Kc] (hU : U ≤ Kc) (lam : Measure U) [IsProbabilityMeasure lam]
    (κ : Measure Kc) [IsFiniteMeasure κ] [κ.IsMulLeftInvariant] (h : G → ℂ) (hc : Continuous h) :
    ∫ k : Kc, ∫ u : U, h ((u : G)⁻¹ * k) ∂lam ∂κ = ∫ k : Kc, h k ∂κ := by sorry
