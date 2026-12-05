-- Prove2me | Theorems.hex_bf.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_GE_KerSeq_kerOp___c30d8eca17b8
-- name    : P2M_GlobalTheory_CompanionTheory_GE_KerSeq_kerOp___c30d8eca17b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:59:22.915797+00:00
-- url     : https://prove2.me/theorems/bf9cb10b-a5db-5394-aaa6-d7a89f04d947
-- title:
--   P2 M Global Theory Companion Theory GE Ker Seq ker Op   c30d8eca17b8: P2 M Global Theory Companion Theory GE Ker Seq ker Op   c30d8eca17b8
-- statement:
--   The P2 M Global Theory Companion Theory GE Ker Seq ker Op   c30d8eca17b8 construction uses the P2 M Global Theory Companion Theory GE Ker Seq ker Op   c30d8eca17b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KerSCShortExact.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KerSCShortExact.lean#L40-L43

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSeq
variable {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules}

theorem P2M_GlobalTheory_CompanionTheory_GE_KerSeq_kerOp___c30d8eca17b8 (T : Fin k → ∀ e, M e ⟶ M (e + 1))
    (hc : ∀ i j e, T i e ≫ T j (e + 1) = T j e ≫ T i (e + 1)) (d : ℕ) (j : Fin k) (e : ℕ) :
    kerOp T hc d j e ≫ kernel.ι _ = kernel.ι _ ≫ diagOp T d j e := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«KerSeq».«kerOp_ι» := P2M_GlobalTheory_CompanionTheory_GE_KerSeq_kerOp___c30d8eca17b8
