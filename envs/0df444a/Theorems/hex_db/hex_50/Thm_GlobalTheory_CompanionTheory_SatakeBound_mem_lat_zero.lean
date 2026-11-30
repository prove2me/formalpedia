-- Prove2me | Theorems.hex_db.hex_50.Thm_GlobalTheory_CompanionTheory_SatakeBound_mem_lat_zero
-- name    : GlobalTheory.CompanionTheory.SatakeBound.mem_lat_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:33.332162+00:00
-- url     : https://prove2.me/theorems/db509b0f-7345-59e6-a3e4-66e11247ede5
-- title:
--   Satake Bound: mem lat zero
-- statement:
--   The Satake Bound construction uses the mem lat zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean#L43-L45

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalityOfLatticeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open MeasureTheory ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.mem_lat_zero {m : ℕ} {x : Fin m → F} :
    x ∈ lat F m 0 ↔ ∀ i, x i ∈ (valuation F).integer := by sorry
