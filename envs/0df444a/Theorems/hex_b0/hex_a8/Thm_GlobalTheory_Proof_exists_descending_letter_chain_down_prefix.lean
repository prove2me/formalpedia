-- Prove2me | Theorems.hex_b0.hex_a8.Thm_GlobalTheory_Proof_exists_descending_letter_chain_down_prefix
-- name    : GlobalTheory.Proof.exists_descending_letter_chain.down_prefix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:24:20.07775+00:00
-- url     : https://prove2.me/theorems/b0a8eb4b-08e3-5bd4-a54a-5d71fda8ddcc
-- title:
--   exists descending letter chain: down prefix
-- statement:
--   The exists descending letter chain construction uses the down prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean#L11-L16

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_descending_letter_chain

theorem GlobalTheory.Proof.exists_descending_letter_chain.down_prefix {T : Type} {m : T → ℕ} {n : ℕ} {u : Fin n → Let m} (hi : Function.Injective u)
    (h : ∀ (l : Fin n) (j : Fin (m (u l).1)), j < (u l).2 → ∃ l' ≤ l, u l' = ⟨(u l).1, j⟩) {k : ℕ} (hk : k ≤ n) :
    Down (u ∘ Fin.castLE hk) := by sorry
