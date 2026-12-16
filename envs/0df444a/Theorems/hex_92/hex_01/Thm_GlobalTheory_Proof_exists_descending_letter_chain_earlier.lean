-- Prove2me | Theorems.hex_92.hex_01.Thm_GlobalTheory_Proof_exists_descending_letter_chain_earlier
-- name    : GlobalTheory.Proof.exists_descending_letter_chain.earlier
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:33:51.168145+00:00
-- url     : https://prove2.me/theorems/9201cd41-7620-539b-ad2f-04f6af41731d
-- title:
--   exists descending letter chain: earlier
-- statement:
--   The exists descending letter chain construction uses the earlier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean#L30-L36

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)

theorem GlobalTheory.Proof.exists_descending_letter_chain.earlier (l : Fin (letters Dw).length) (j : Fin (Dw.mult ((letters Dw).get l).1))
    (hj : j < ((letters Dw).get l).2) : ∃ l' ≤ l, (letters Dw).get l' = ⟨((letters Dw).get l).1, j⟩ := by sorry
