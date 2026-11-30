-- Prove2me | Theorems.hex_96.hex_86.Thm_GlobalTheory_CompanionTheory_JSBound_div_extM
-- name    : GlobalTheory.CompanionTheory.JSBound.div_extM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:51:57.963546+00:00
-- url     : https://prove2.me/theorems/9686e85f-f0ff-57cc-9897-0bf8c507a23a
-- title:
--   JSBound: div ext M
-- statement:
--   The JSBound construction uses the div ext M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L309-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L309-L320

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.JSBound.div_extM {k : ℕ} (c : ℕ) (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (hk : k + 1 ≤ n) (h : Div c (t - 1)) : Div c (extM n t - 1) := by sorry
