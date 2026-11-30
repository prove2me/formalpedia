-- Prove2me | Theorems.hex_4a.hex_f7.Thm_GlobalTheory_PrimePart_ker_isMaximal_card
-- name    : GlobalTheory.PrimePart.ker_isMaximal_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:53.443333+00:00
-- url     : https://prove2.me/theorems/4af729d0-745d-4cdd-9fa2-e00a0ebf0561
-- title:
--   Prime Part: ker is Maximal card
-- statement:
--   The Prime Part construction uses the ker is Maximal card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeBelowComplexEmbeddingLabelIsMaximalCard.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeBelowComplexEmbeddingLabelIsMaximalCard.lean#L10-L31

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_86.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeBelowComplexEmbeddingLabelIsMaximalCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
open GlobalTheory GlobalTheory.PrimePart

theorem GlobalTheory.PrimePart.ker_isMaximal_card {E k : Type} [Field E] [NumberField E] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : 𝓞 E →+* k) :
    (RingHom.ker f).IsMaximal ∧ ∃ h : ℕ, 0 < h ∧ Nat.card (𝓞 E ⧸ RingHom.ker f) = p ^ h := by sorry
