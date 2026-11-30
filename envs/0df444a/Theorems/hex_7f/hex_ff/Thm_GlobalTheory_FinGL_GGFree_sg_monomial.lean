-- Prove2me | Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FinGL_GGFree_sg_monomial
-- name    : GlobalTheory.FinGL.GGFree.sg_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:13:30.945707+00:00
-- url     : https://prove2.me/theorems/7fff8084-ac72-5046-813c-f61c0f0589ef
-- title:
--   GGFree: sg monomial
-- statement:
--   The GGFree construction uses the sg monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L339-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L339-L395

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.GGFree.sg_monomial (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (n : GL (Fin r) F) (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ)
    (hn : (n : Matrix (Fin r) (Fin r) F) = Matrix.of fun a c => if a = w c then (t c : F) else 0)
    (hg : ∀ a ∈ unip F r, ∀ b ∈ unip F r, a * n = n * b → ψ (edgeSum supEdge a) = ψ (edgeSum supEdge b)) :
    sg n = n := by sorry
