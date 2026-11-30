-- Prove2me | Theorems.hex_6c.hex_8d.Thm_GlobalTheory_ConjugateNegativeSquare_conjugate_rt
-- name    : GlobalTheory.ConjugateNegativeSquare.conjugate_rt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:23.18324+00:00
-- url     : https://prove2.me/theorems/6c8de83c-78c4-511f-b852-d14282a49cbb
-- title:
--   Conjugate Negative Square: conjugate rt
-- statement:
--   The Conjugate Negative Square construction uses the conjugate rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjEqNegOfSqEqNegNat.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjEqNegOfSqEqNegNat.lean#L31-L42

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjEqNegOfSqEqNegNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugateNegativeSquare
open NumberField

theorem GlobalTheory.ConjugateNegativeSquare.conjugate_rt {E : Type} [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (σ : E →+* ℂ) :
    (ComplexEmbedding.conjugate σ : E → ℂ) (↑(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host.rt H) : E) =
      -(σ : E → ℂ) (↑(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host.rt H) : E) := by sorry
