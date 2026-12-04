-- Prove2me | Theorems.hex_96.hex_b7.Thm_GlobalTheory_Points_PtsOver_secondCountableTopology
-- name    : GlobalTheory.Points.PtsOver.secondCountableTopology
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:02:29.507639+00:00
-- url     : https://prove2.me/theorems/96b78469-45d0-52fc-813e-fd4c4885efcc
-- title:
--   Pts Over: second Countable Topology
-- statement:
--   The Pts Over construction uses the second Countable Topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L103-L110

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
  {X S : Scheme.{0}}

theorem GlobalTheory.Points.PtsOver.secondCountableTopology [T1Space C] [SecondCountableTopology C] (p : X ⟶ S)
    [LocallyOfFiniteType p] [QuasiCompact p] (s : Sp C ⟶ S) : SecondCountableTopology (PtsOver p s) := by sorry
