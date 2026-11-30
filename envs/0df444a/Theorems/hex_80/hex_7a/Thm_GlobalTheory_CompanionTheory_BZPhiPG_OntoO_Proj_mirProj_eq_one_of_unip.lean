-- Prove2me | Theorems.hex_80.hex_7a.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_Proj_mirProj_eq_one_of_unip
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OntoO.Proj.mirProj_eq_one_of_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:34:51.110624+00:00
-- url     : https://prove2.me/theorems/807a62f9-ab66-5208-874c-0773079a76ed
-- title:
--   Proj: mir Proj eq one of unip
-- statement:
--   The Proj construction uses the mir Proj eq one of unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOpenCellRetraction.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOpenCellRetraction.lean#L39-L44

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_c1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOpenCellRetraction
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO GlobalTheory.CompanionTheory.BZPhiPG.OntoO.Proj
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.OntoO.Proj.mirProj_eq_one_of_unip (n : ℕ) (u : Mir k n) (v : Multiplicative (Fin n → k))
    (hu : (u : GL (Fin (n + 1)) k) = unip k n v) : mirabolicProjection k n u = 1 := by sorry
