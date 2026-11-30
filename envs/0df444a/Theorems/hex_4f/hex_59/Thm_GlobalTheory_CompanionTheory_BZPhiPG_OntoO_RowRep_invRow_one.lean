-- Prove2me | Theorems.hex_4f.hex_59.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_RowRep_invRow_one
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OntoO.RowRep.invRow_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:36:49.147744+00:00
-- url     : https://prove2.me/theorems/4f59360e-0d8a-589c-b980-724374f9a186
-- title:
--   Row Rep: inv Row one
-- statement:
--   The Row Rep construction uses the inv Row one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastRowUpdateNhdsGeneration.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastRowUpdateNhdsGeneration.lean#L66-L67

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_0b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGeneration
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO GlobalTheory.CompanionTheory.BZPhiPG.OntoO.RowRep
variable {k : Type} [Field k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.BZPhiPG.OntoO.RowRep.invRow_one : invRow (1 : GL (Fin (n + 1)) k) (Fin.last n) = 1 := by sorry
