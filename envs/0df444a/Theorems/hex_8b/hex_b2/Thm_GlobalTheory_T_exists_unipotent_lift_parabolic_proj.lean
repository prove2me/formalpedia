-- Prove2me | Theorems.hex_8b.hex_b2.Thm_GlobalTheory_T_exists_unipotent_lift_parabolic_proj
-- name    : GlobalTheory.T.exists_unipotent_lift_parabolic_proj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:29.183714+00:00
-- url     : https://prove2.me/theorems/8bb2a165-cb70-45f4-855d-a1cb4349f782
-- title:
--   T: exists unipotent lift parabolic proj
-- statement:
--   The T construction uses the exists unipotent lift parabolic proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipotentLiftParabolicProjStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipotentLiftParabolicProjStatement.lean#L8-L11

import Mathlib
import Definitions.hex_7e.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProj
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_5c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unipotent_lift_parabolic_proj : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ) (n : MirUin k (j + 1)),
    ∃ (u : MirUin k (m + (j + 1))) (hh : (u : Mir k (m + (j + 1))) ∈ MirabolicParabolic k m (j + 1)),
      gpProj k m (j + 1) ⟨u, hh⟩ = (1, (n : Mir k (j + 1))) := by sorry
