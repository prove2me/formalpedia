-- Prove2me | Theorems.hex_b4.hex_5b.Thm_GlobalTheory_Proof_exists_descending_letter_chain_pairwise_letters
-- name    : GlobalTheory.Proof.exists_descending_letter_chain.pairwise_letters
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:18:17.07671+00:00
-- url     : https://prove2.me/theorems/b45ba9fc-0f09-5cc3-ab9f-ff8c7663114c
-- title:
--   exists descending letter chain: pairwise letters
-- statement:
--   The exists descending letter chain construction uses the pairwise letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean#L20-L28

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChain
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)

theorem GlobalTheory.Proof.exists_descending_letter_chain.pairwise_letters : (letters Dw).Pairwise fun a b => a.1 = b.1 → (a.2 : ℕ) ≤ (b.2 : ℕ) := by sorry
