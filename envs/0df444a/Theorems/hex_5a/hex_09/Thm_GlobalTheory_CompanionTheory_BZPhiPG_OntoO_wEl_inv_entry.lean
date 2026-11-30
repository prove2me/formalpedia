-- Prove2me | Theorems.hex_5a.hex_09.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_wEl_inv_entry
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_inv_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:41:45.862189+00:00
-- url     : https://prove2.me/theorems/5a099000-1419-5211-9129-bf46aa92cef0
-- title:
--   Onto O: w El inv entry
-- statement:
--   The Onto O construction uses the w El inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylNotMemClosedCell.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylNotMemClosedCell.lean#L30-L43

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
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_inv_entry (i t : ℕ) (c : Fin ((i + 1) + t + 1)) (hc : (c : ℕ) = i) :
    ((((wEl k i t)⁻¹ : Mir k ((i + 1) + t + 1)) : GL (Fin ((i + 1) + t + 2)) k) :
      Matrix (Fin ((i + 1) + t + 2)) (Fin ((i + 1) + t + 2)) k)
      (Fin.castSucc (Fin.last ((i + 1) + t))) (Fin.castSucc c) = 1 := by sorry
