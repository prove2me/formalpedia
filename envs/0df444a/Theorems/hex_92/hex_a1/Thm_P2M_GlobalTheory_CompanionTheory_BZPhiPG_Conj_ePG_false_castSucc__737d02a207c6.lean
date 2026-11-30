-- Prove2me | Theorems.hex_92.hex_a1.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_false_castSucc__737d02a207c6
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_false_castSucc__737d02a207c6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:59.893343+00:00
-- url     : https://prove2.me/theorems/92a129b3-3231-50b9-b7c9-2e60347b34d5
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Conj e PG false cast Succ  737d02a207c6: P2 M Global Theory Companion Theory BZPhi PG Conj e PG false cast Succ  737d02a207c6
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Conj e PG false cast Succ  737d02a207c6 construction uses the P2 M Global Theory Companion Theory BZPhi PG Conj e PG false cast Succ  737d02a207c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L93-L95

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

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_false_castSucc__737d02a207c6 (i t : ℕ) (y : Fin (i + 1)) :
    ePG (i + 1) (t + 1) ⟨false, Fin.castSucc y⟩ = Fin.castSucc (Fin.castAdd (t + 1) y) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«Conj».«ePG_false_castSucc'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_Conj_ePG_false_castSucc__737d02a207c6
