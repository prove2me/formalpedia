-- Prove2me | Theorems.hex_67.hex_4f.Thm_GlobalTheory_BoundarySmooth_sec_continuousAt
-- name    : GlobalTheory.BoundarySmooth.sec_continuousAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:53.194823+00:00
-- url     : https://prove2.me/theorems/674f372c-456f-4be7-8fb3-772640635738
-- title:
--   Boundary Smooth: sec continuous At
-- statement:
--   The Boundary Smooth construction uses the sec continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L11-L22

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.BoundarySmooth.sec_continuousAt (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hs : IsSection A L s) (y0 : X) : ContinuousAt (s y0) y0 := by sorry
