-- Prove2me | Theorems.hex_a4.hex_64.Thm_GlobalTheory_Orb_IsGroupCoord_starFn_mem
-- name    : GlobalTheory.Orb.IsGroupCoord.starFn_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:13:27.002477+00:00
-- url     : https://prove2.me/theorems/a464a70a-4869-5b68-9aaf-616e5a6d69c6
-- title:
--   Is Group Coord: star Fn mem
-- statement:
--   The Is Group Coord construction uses the star Fn mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L137-L140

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

theorem GlobalTheory.Orb.IsGroupCoord.starFn_mem (h : IsGroupCoord c) (hf : f ∈ CcSmooth c) : starFn f ∈ CcSmooth c := by sorry
