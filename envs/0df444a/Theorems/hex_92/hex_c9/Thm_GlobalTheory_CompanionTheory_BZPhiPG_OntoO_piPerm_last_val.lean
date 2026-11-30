-- Prove2me | Theorems.hex_92.hex_c9.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_piPerm_last_val
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OntoO.piPerm_last_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:41:47.284445+00:00
-- url     : https://prove2.me/theorems/92c97cbd-da44-58d4-8757-24a5689166d4
-- title:
--   Onto O: pi Perm last val
-- statement:
--   The Onto O construction uses the pi Perm last val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylNotMemClosedCell.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylNotMemClosedCell.lean#L12-L26

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_69.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO

theorem GlobalTheory.CompanionTheory.BZPhiPG.OntoO.piPerm_last_val (i t : ℕ) : ((piPerm i t (Fin.last ((i + 1) + t)) : Fin ((i + 1) + t + 1)) : ℕ) = i := by sorry
