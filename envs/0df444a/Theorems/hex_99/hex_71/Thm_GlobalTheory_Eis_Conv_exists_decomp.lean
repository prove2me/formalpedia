-- Prove2me | Theorems.hex_99.hex_71.Thm_GlobalTheory_Eis_Conv_exists_decomp
-- name    : GlobalTheory.Eis.Conv.exists_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:16.187228+00:00
-- url     : https://prove2.me/theorems/99714509-df66-51a3-b2cf-613c1d7454b8
-- title:
--   Conv: exists decomp
-- statement:
--   The Conv construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L58-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L58-L115

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
variable [Invertible (2 : A)]

theorem GlobalTheory.Eis.Conv.exists_decomp {σ : A →+* A} (hσ : ∀ x, σ (σ x) = x) {U : GL n A} (hU : cT σ U.1 = U.1) {p : GL ι A}
    (hp : p ∈ UJ σ (dblGram e U.1)) (hk : KeepsDiag e p.1) : ∃ (β : GL n A) (S : Matrix n n A), cT σ S = -S ∧
      leviMat e p.1 = (cti σ β * U).1 ∧
      blkGL e (1, U) * cayley e * p = uni e S * blkGL e (cti σ β * U, β) * cayley e := by sorry
