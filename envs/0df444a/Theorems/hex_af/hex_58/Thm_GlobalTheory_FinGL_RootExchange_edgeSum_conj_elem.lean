-- Prove2me | Theorems.hex_af.hex_58.Thm_GlobalTheory_FinGL_RootExchange_edgeSum_conj_elem
-- name    : GlobalTheory.FinGL.RootExchange.edgeSum_conj_elem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:45.444225+00:00
-- url     : https://prove2.me/theorems/af58b17a-5d53-51a4-a4a8-35c88fa10691
-- title:
--   Root Exchange: edge Sum conj elem
-- statement:
--   The Root Exchange construction uses the edge Sum conj elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L280-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L280-L290

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.RootExchange.edgeSum_conj_elem {ρ k : ℕ} {a c p q : Fin r} (ha : a.val = ρ) (hc : c.val = ρ + k + 1) (h : p ≠ q)
    (hs : (p.val = ρ ∧ ρ < q.val) ∨ (q.val = ρ + k + 1 ∧ p.val ≤ ρ + k)) (t : F) {g : GL (Fin r) F}
    (hg : g ∈ unip F r) :
    edgeSum (symEdge (ρ + 1) k) (g⁻¹ * elem h t * g) =
      ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) a p * t * (g : Matrix (Fin r) (Fin r) F) q c := by sorry
