-- Prove2me | Theorems.hex_67.hex_c6.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_cont_cpt
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.cont_cpt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:21.080668+00:00
-- url     : https://prove2.me/theorems/67c6fd3a-0ea3-4ad6-9dc6-0da6a8d1ee93
-- title:
--   KX: cont cpt
-- statement:
--   The KX construction uses the cont cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L8-L12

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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.cont_cpt {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {h : X × Y → ℂ} (hc : Continuous h) : Continuous fun x => ∫ y, h (x, y) ∂ν := by sorry
