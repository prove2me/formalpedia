-- Prove2me | Theorems.hex_95.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_true__df6f33150dd3
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_true__df6f33150dd3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:57.327538+00:00
-- url     : https://prove2.me/theorems/958077dd-e2b8-574b-92c8-15c6966d97c4
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Conj e PG true  df6f33150dd3: P2 M Global Theory Companion Theory BZPhi PG Conj e PG true  df6f33150dd3
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Conj e PG true  df6f33150dd3 construction uses the P2 M Global Theory Companion Theory BZPhi PG Conj e PG true  df6f33150dd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L97-L99

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFactorizationCharacterTrivial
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Conj
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_true__df6f33150dd3 (i t : ℕ) (y : Fin (t + 1)) :
    ePG (i + 1) (t + 1) ⟨true, y⟩ = Fin.castSucc (Fin.natAdd (i + 1) y) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«Conj».«ePG_true'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_true__df6f33150dd3
