-- Prove2me | Theorems.hex_b3.hex_ac.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Conj_unip_mul_glEmb
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Conj.unip_mul_glEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:32:24.84335+00:00
-- url     : https://prove2.me/theorems/b3ac2c8e-45bd-4051-b478-f0dc70026f65
-- title:
--   Conj: unip mul gl Emb
-- statement:
--   The Conj construction uses the unip mul gl Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L29-L35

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

theorem GlobalTheory.CompanionTheory.BZPhiPG.Conj.unip_mul_glEmb (n : ℕ) (g : GL (Fin n) k) (a b c : Fin n → k)
    (h : ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec a = b + c) :
    unip k n (Multiplicative.ofAdd a) * glEmb k n g =
      glEmb k n g * unip k n (Multiplicative.ofAdd b) * unip k n (Multiplicative.ofAdd c) := by sorry
