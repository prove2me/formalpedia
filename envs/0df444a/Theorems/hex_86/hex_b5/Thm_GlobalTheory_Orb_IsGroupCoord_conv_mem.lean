-- Prove2me | Theorems.hex_86.hex_b5.Thm_GlobalTheory_Orb_IsGroupCoord_conv_mem
-- name    : GlobalTheory.Orb.IsGroupCoord.conv_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:00:56.688529+00:00
-- url     : https://prove2.me/theorems/86b51e9a-9896-515c-a293-154da0e638ce
-- title:
--   Is Group Coord: conv mem
-- statement:
--   The Is Group Coord construction uses the conv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L152-L153

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H X : Type} [Group H] [TopologicalSpace H] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [IsTopologicalGroup H] {c : H → X} {f f' : H → ℂ}
variable [FiniteDimensional ℝ X]
variable [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]

theorem GlobalTheory.Orb.IsGroupCoord.conv_mem (h : IsGroupCoord c) (hf : f ∈ CcSmooth c) (hf' : f' ∈ CcSmooth c) :
    conv μ f f' ∈ CcSmooth c := by sorry
