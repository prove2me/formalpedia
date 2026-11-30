-- Prove2me | Theorems.hex_aa.hex_ae.Thm_GroundTheory_Automorphic_RightCosetSpace_inv_eq_self_of_isMulRightInvariant
-- name    : GroundTheory.Automorphic.RightCosetSpace.inv_eq_self_of_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:26.476026+00:00
-- url     : https://prove2.me/theorems/aaaef61c-7be0-527c-80c5-c5ec39f0a0eb
-- title:
--   Right Coset Space: inv eq self of is Mul Right Invariant
-- statement:
--   The Right Coset Space construction uses the inv eq self of is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L58-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L58-L78

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
omit [T2Space H]

theorem GroundTheory.Automorphic.RightCosetSpace.inv_eq_self_of_isMulRightInvariant (ν : Measure H) [ν.IsHaarMeasure]
    [ν.IsMulRightInvariant] : ν.inv = ν := by sorry
