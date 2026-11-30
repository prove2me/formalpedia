-- Prove2me | Theorems.hex_4a.hex_50.Thm_GlobalTheory_CompanionTheory_MoyPrasad_isCompact_Gx
-- name    : GlobalTheory.CompanionTheory.MoyPrasad.isCompact_Gx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:49.939234+00:00
-- url     : https://prove2.me/theorems/4a5052af-6aa1-51e4-ac88-462e20ef65a1
-- title:
--   Moy Prasad: is Compact Gx
-- statement:
--   The Moy Prasad construction uses the is Compact Gx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactParahoricSubgroup.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactParahoricSubgroup.lean#L9-L18

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_3f.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactParahoricSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasad

theorem GlobalTheory.CompanionTheory.MoyPrasad.isCompact_Gx : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), IsCompact (Gx k e : Set (GL (Fin n) k)) := by sorry
