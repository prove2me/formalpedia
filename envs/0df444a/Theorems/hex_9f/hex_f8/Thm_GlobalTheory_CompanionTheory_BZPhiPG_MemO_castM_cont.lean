-- Prove2me | Theorems.hex_9f.hex_f8.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemO_castM_cont
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.MemO.castM_cont
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:34.523464+00:00
-- url     : https://prove2.me/theorems/9ff85a69-116b-517e-9cb7-42534f754898
-- title:
--   Mem O: cast M cont
-- statement:
--   The Mem O construction uses the cast M cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationInduced.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationInduced.lean#L25-L27

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_e3.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylConjParabolicProjStatement
import Definitions.hex_72.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFactorizationCharacterTrivialStatement
import Definitions.hex_6d.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMulVecChangeModulusStatement
import Definitions.hex_5f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoinvariantLeviActionStatement
import Definitions.hex_d7.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentCharacterTrivialStatement
import Definitions.hex_23.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharactersProductOneStatement
import Definitions.hex_a7.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceOrbitCoefficientStatement
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportCompactModParabolicOffClosedStatement
import Definitions.hex_7e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellAltBis
import Definitions.hex_ad.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellDoubleCosetUniquenessStatement
import Definitions.hex_bf.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInduced
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.MemO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.MemO.castM_cont {a b : ℕ} (e : a = b) : Continuous (castM k e) ∧ Continuous (castM k e).symm := by sorry
