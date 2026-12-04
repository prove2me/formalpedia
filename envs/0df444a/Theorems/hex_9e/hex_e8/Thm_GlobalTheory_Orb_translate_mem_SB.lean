-- Prove2me | Theorems.hex_9e.hex_e8.Thm_GlobalTheory_Orb_translate_mem_SB
-- name    : GlobalTheory.Orb.translate_mem_SB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:13:46.322051+00:00
-- url     : https://prove2.me/theorems/9ee81316-82ab-54ea-a650-d94d2540f2b4
-- title:
--   Orb: translate mem SB
-- statement:
--   The Orb construction uses the translate mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L170-L171

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.Orb.translate_mem_SB {f : G → ℂ} (h : f ∈ SB G) (a b : G) : (fun g => f (a * g * b)) ∈ SB G := by sorry
