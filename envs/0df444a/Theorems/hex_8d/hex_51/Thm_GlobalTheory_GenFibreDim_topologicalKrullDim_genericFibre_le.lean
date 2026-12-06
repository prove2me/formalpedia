-- Prove2me | Theorems.hex_8d.hex_51.Thm_GlobalTheory_GenFibreDim_topologicalKrullDim_genericFibre_le
-- name    : GlobalTheory.GenFibreDim.topologicalKrullDim_genericFibre_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:06:12.637296+00:00
-- url     : https://prove2.me/theorems/8d517cfe-db4b-5805-b34c-395defda8f1d
-- title:
--   Gen Fibre Dim: topological Krull Dim generic Fibre le
-- statement:
--   The Gen Fibre Dim construction uses the topological Krull Dim generic Fibre le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreDimensionLe.lean#L38-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreDimensionLe.lean#L38-L90

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_c3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreDimensionLe
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
open GlobalTheory GlobalTheory.GenFibreDim
attribute [local instance low] specializationOrder

theorem GlobalTheory.GenFibreDim.topologicalKrullDim_genericFibre_le : ∀ (B Y : Scheme.{0}) [IsIntegral B] (d e : ℕ),
    topologicalKrullDim B = (d : ℕ) → topologicalKrullDim Y ≤ (d + e : ℕ) →
    ∀ (f : Y ⟶ B) [UniversallyClosed f] (G : Scheme.{0}) (j : G ⟶ Y) (s : G ⟶ Sp B.functionField),
    IsPullback j s f (B.fromSpecStalk (genericPoint B)) → topologicalKrullDim G ≤ (e : ℕ) := by sorry
