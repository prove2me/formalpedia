-- Prove2me | Theorems.hex_73.hex_ad.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mem_of_mirProj_eq_one__09caab007a0e
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mem_of_mirProj_eq_one__09caab007a0e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:49:11.914447+00:00
-- url     : https://prove2.me/theorems/73ad3eba-6a7f-4ed5-9e8d-cfdee8968ad6
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Grp mem of mir Proj eq one  09caab007a0e: P2 M Global Theory Companion Theory BZPhi PG Grp mem of mir Proj eq one  09caab007a0e
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Grp mem of mir Proj eq one  09caab007a0e construction uses the P2 M Global Theory Companion Theory BZPhi PG Grp mem of mir Proj eq one  09caab007a0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean#L24-L43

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

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mem_of_mirProj_eq_one__09caab007a0e {n : ℕ} (u : Mir k n) (hu : mirabolicProjection k n u = 1) : u ∈ MirUin k n := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«Grp».«mem_of_mirProj_eq_one'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mem_of_mirProj_eq_one__09caab007a0e
