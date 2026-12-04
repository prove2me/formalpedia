-- Prove2me | Theorems.hex_87.hex_32.Thm_GlobalTheory_PDivGroup_finrank_quot_kerIdeal_mul_of_idem
-- name    : GlobalTheory.PDivGroup.finrank_quot_kerIdeal_mul_of_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:46:00.42752+00:00
-- url     : https://prove2.me/theorems/8732d039-289b-5b3d-b0b0-8e45eb2f49f7
-- title:
--   PDiv Group: finrank quot ker Ideal mul of idem
-- statement:
--   The PDiv Group construction uses the finrank quot ker Ideal mul of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKernelIdealMulOfIdempotents.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKernelIdealMulOfIdempotents.lean#L9-L25

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAppEqBialgHomKernelIdealOfIdempotentsStatement
import Definitions.hex_6c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealMulOfIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.finrank_quot_kerIdeal_mul_of_idem (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (G : PDivGroup p k) (u v : G ⟶ G) (huv : u + v = 𝟙 G) (h1 : u ≫ v = 0) (h2 : v ≫ u = 0)
    (n : ℕ) :
    Module.finrank k (G.A n ⧸ kerIdeal (u.app n)) * Module.finrank k (G.A n ⧸ kerIdeal (v.app n)) =
      p ^ (n * G.height) := by sorry
