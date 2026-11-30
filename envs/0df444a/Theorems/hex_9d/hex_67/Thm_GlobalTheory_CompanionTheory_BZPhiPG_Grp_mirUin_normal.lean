-- Prove2me | Theorems.hex_9d.hex_67.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mirUin_normal
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Grp.mirUin_normal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:24:46.878473+00:00
-- url     : https://prove2.me/theorems/9d671f74-fae6-5c9d-a809-02ee28d87b83
-- title:
--   Grp: mir Uin normal
-- statement:
--   The Grp construction uses the mir Uin normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean#L45-L47

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ec.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaOpenMirabolic
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Grp
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Grp.mirUin_normal (n : ℕ) : (MirUin k n).Normal := by sorry
