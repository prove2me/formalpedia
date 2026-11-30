-- Prove2me | Theorems.hex_57.hex_e8.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Conj_unip_ll
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Conj.unip_ll
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:26.941673+00:00
-- url     : https://prove2.me/theorems/57e8b313-6928-5b29-817f-f2f23ef6d7fa
-- title:
--   Conj: unip ll
-- statement:
--   The Conj construction uses the unip ll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L24-L27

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

theorem GlobalTheory.CompanionTheory.BZPhiPG.Conj.unip_ll (n : ℕ) (v : Fin n → k) :
    (unip k n (Multiplicative.ofAdd v)).val (Fin.last n) (Fin.last n) = 1 := by sorry
