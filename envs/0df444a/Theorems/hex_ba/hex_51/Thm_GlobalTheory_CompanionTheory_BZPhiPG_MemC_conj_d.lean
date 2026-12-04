-- Prove2me | Theorems.hex_ba.hex_51.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_conj_d
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.MemC.conj_d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:40:11.772123+00:00
-- url     : https://prove2.me/theorems/ba51a881-b69b-52e2-95c3-f588a85d5000
-- title:
--   Mem C: conj d
-- statement:
--   The Mem C construction uses the conj d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationInduced.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationInduced.lean#L33-L37

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_9e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCompactModParabolicStatement
import Definitions.hex_6a.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceLocalCoefficientStatement
import Definitions.hex_48.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbeddingStatement
import Definitions.hex_e4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCommuteShiftedEmbeddingStatement
import Definitions.hex_2f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentActionTrivialStatement
import Definitions.hex_1f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantLeviActionModulusStatement
import Definitions.hex_33.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusMirabolicBlockFactorStatement
import Definitions.hex_be.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLinearChangeModulusStatement
import Definitions.hex_4a.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConstancyTwistedTranslateStatement
import Definitions.hex_11.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.MemC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.MemC.conj_d {i t : ℕ} (h : MirabolicParabolic k (i + 1) t) (d : Fin (t + 1) → k) :
    ∃ u : HPG k (i + 1) (t + 1), (pgProj k (i + 1) (t + 1) u).1 ∈ MirUin k (i + 1) ∧ (pgProj k (i + 1) (t + 1) u).2 = 1 ∧
      dEmb k i t d * sEmb k ((i + 1) + t) (h : Mir k ((i + 1) + t)) =
        sEmb k ((i + 1) + t) (h : Mir k ((i + 1) + t)) * (u : Mir k ((i + 1) + t + 1)) *
          dEmb k i t (((((gpProj k (i + 1) t h).2 : Mir k t) : GL (Fin (t + 1)) k)⁻¹ : GL (Fin (t + 1)) k).val *ᵥ d) := by sorry
